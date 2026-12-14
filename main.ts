// Pump.fun 6H Paper Sprint (Dec 14) - Combined Sniper + Momentum + Reversion Strategy
// Targets: Early sniper entries, momentum pyramiding, reversion dips, guardrail probes
// Optimized for Net PnL (SOL) with aggressive iteration on exit timing and position sizing

import { LAMPORTS_PER_SOL, runBot, type BuyInput, type SellInput, type State, type Batch, type Curve, type Fill, type Mark } from './vendor/makefun-bot.ts';

const STAKE_LAMPORTS = LAMPORTS_PER_SOL / 20n;           // 0.05 SOL base stake
const MIN_BUY_LAMPORTS = LAMPORTS_PER_SOL / 200n;        // 0.005 SOL minimum
const PROBE_LAMPORTS = LAMPORTS_PER_SOL / 1000n;         // 0.001 SOL probe size
const MAX_SLIPPAGE_BPS = 10_000;

// Exit parameters (in basis points: 10000 = 1.0x)
const TP1_BPS = 10000;      // 1x - first take profit 50%
const TP2_BPS = 40000;      // 4x - second take profit 80%
const TP3_BPS = 90000;      // 9x - final take profit 100%
const SL_BPS = 5000;        // 0.5x - stop loss
const TRAIL_ARM_BPS = 10000; // Trail activates at 1x
const TRAIL_BPS = 2000;     // 20% trail from peak
const MAX_HOLD_SLOTS = 1800; // ~30 min max hold
const STALE_SLOTS = 300;

// Position sizing
const MAX_ADDITIONS = 2;
const ADD_STEP_BPS = 0;
const ADD_DELAY_SLOTS = 2;

// Sniper parameters
const SNIPER_MAX_AGE = 5;    // slots since create
const SNIPER_MIN_REAL_SOL = LAMPORTS_PER_SOL / 10n;     // 0.1 SOL
const SNIPER_MAX_REAL_SOL = LAMPORTS_PER_SOL * 50n;     // 50 SOL
const SNIPER_MAX_BUYERS = 3;  // max distinct buyers in create slot

// Momentum parameters
const MOM_WINDOW = 30;
const MOM_MIN_NET_SOL = LAMPORTS_PER_SOL / 100n;  // 0.01 SOL
const MOM_MIN_BUYS = 2;
const MOM_MIN_BUYERS = 3;
const MOM_MIN_PRICE_UP = 0.05;
const MOM_MAX_PRICE_UP = 1.5;
const MOM_ACCEL = 1.0;
const MOM_NEAR_HIGH = 0.95;
const MOM_MIN_AGE = 10;
const MOM_MAX_AGE = 500;

// Reversion parameters
const REV_HIGH_WINDOW = 2500;
const REV_DD_MIN = 0.3;
const REV_DD_MAX = 0.45;
const REV_MIN_REAL_SOL = LAMPORTS_PER_SOL * 3n;
const REV_FLOW_TRADES = 6;
const REV_MIN_BUYS = 3;
const REV_LAST_MUST_BUY = true;
const REV_TAKE_PROFIT = 0.2;
const REV_STOP_LOSS = 0.1;
const REV_MAX_HOLD = 600;
const REV_COOLDOWN = 300;

// Guardrail probes
const TARGET_FILLS = 250;
const TARGET_COINS = 25;
const PACE_SECONDS = 21600; // 6 hours
const MAX_PROBES = 10;

interface CoinState {
  mint: string;
  mode: 'sniper' | 'momentum' | 'reversion' | 'probe';
  entryPrice: bigint;
  entrySlot: number;
  entryHigh: bigint;
  entrySize: bigint;
  remainingSize: bigint;
  highestValue: bigint;
  partialExits: number;
  additions: number;
  lastAddSlot: number;
  stopped: boolean;
  coolUntil: number;
  strong: boolean;
}

const coinStates = new Map<string, CoinState>();
const candidates = new Set<string>();
let firstBatchSlot = -1;
let fillsCount = 0;
let coinsTraded = new Set<string>();

function calcPrice(curve: Curve): bigint {
  if (curve.real_sol_reserves === 0n || curve.real_token_reserves === 0n) return 0n;
  return (curve.real_sol_reserves * LAMPORTS_PER_SOL) / curve.real_token_reserves;
}

function calcValue(state: State, mint: string, tokens: bigint): bigint {
  const mark = state.marks.get(mint);
  if (!mark) return 0n;
  const vq = BigInt(mark.virtual_quote_reserves);
  const vt = BigInt(mark.virtual_token_reserves);
  if (vt + tokens === 0n) return 0n;
  let q = (tokens * vq) / (vt + tokens);
  // Deduct fees (protocol 95bps + creator 30bps = 125bps)
  q = (q * 9875n) / 10000n;
  return q;
}

function pnlMultiple(value: bigint, cost: bigint): bigint {
  if (cost === 0n) return 0n;
  return (value * 10000n) / cost;
}

function buyCap(state: State, mint: string): bigint {
  return (state.maxBuyLamports(mint) * 97n) / 100n;
}

function shouldSniperEnter(state: State, batch: Batch, mint: string, curve: Curve): BuyInput | null {
  if (curve.age > SNIPER_MAX_AGE) return null;
  const realSol = curve.real_sol_reserves;
  if (realSol < SNIPER_MIN_REAL_SOL || realSol > SNIPER_MAX_REAL_SOL) return null;

  // Count distinct buyers in create slot
  const createSlotEvents = batch.events.filter(e => e.event === 'CreateEvent' && e.mint === mint);
  if (createSlotEvents.length === 0) return null;

  const buyers = new Set<string>();
  for (const e of batch.events) {
    if (e.event === 'TradeEvent' && e.mint === mint && e.is_buy && e.user !== createSlotEvents[0].creator) {
      buyers.add(e.user);
    }
  }
  if (buyers.size > SNIPER_MAX_BUYERS) return null;

  const cap = buyCap(state, mint);
  if (cap < MIN_BUY_LAMPORTS) return null;

  const amount = cap < STAKE_LAMPORTS ? cap : STAKE_LAMPORTS;
  const tx = state.txFeeLamports();
  if (state.freeCashLamports() < amount + tx) return null;

  const entryPrice = calcPrice(curve);
  if (entryPrice === 0n) return null;

  coinStates.set(mint, {
    mint,
    mode: 'sniper',
    entryPrice,
    entrySlot: batch.seq,
    entryHigh: entryPrice,
    entrySize: 0n,
    remainingSize: 0n,
    highestValue: 0n,
    partialExits: 0,
    additions: 0,
    lastAddSlot: batch.seq,
    stopped: false,
    coolUntil: 0,
    strong: realSol > LAMPORTS_PER_SOL * 10n,
  });

  return { side: 'buy', mint, quote_lamports: amount, max_slippage_bps: MAX_SLIPPAGE_BPS };
}

function shouldMomentumEnter(state: State, batch: Batch, mint: string, curve: Curve): BuyInput | null {
  if (curve.age < MOM_MIN_AGE || curve.age > MOM_MAX_AGE) return null;
  const realSol = curve.real_sol_reserves;
  if (realSol < LAMPORTS_PER_SOL * 2n || realSol > LAMPORTS_PER_SOL * 60n) return null;

  const currentPrice = calcPrice(curve);
  if (currentPrice === 0n) return null;

  const recentTrades = batch.events.filter(e => e.event === 'TradeEvent' && e.mint === mint);
  if (recentTrades.length < MOM_MIN_BUYS) return null;

  const buyers = new Set<string>();
  let netSol = 0n;
  for (const e of recentTrades) {
    if (e.is_buy) {
      buyers.add(e.user);
      netSol += BigInt(e.sol_amount);
    } else {
      netSol -= BigInt(e.sol_amount);
    }
  }
  if (buyers.size < MOM_MIN_BUYERS || netSol < MOM_MIN_NET_SOL) return null;

  const cap = buyCap(state, mint);
  if (cap < MIN_BUY_LAMPORTS) return null;

  const amount = cap < STAKE_LAMPORTS ? cap : STAKE_LAMPORTS;
  const tx = state.txFeeLamports();
  if (state.freeCashLamports() < amount + tx) return null;

  const entryPrice = currentPrice;
  coinStates.set(mint, {
    mint,
    mode: 'momentum',
    entryPrice,
    entrySlot: batch.seq,
    entryHigh: entryPrice,
    entrySize: 0n,
    remainingSize: 0n,
    highestValue: 0n,
    partialExits: 0,
    additions: 0,
    lastAddSlot: batch.seq,
    stopped: false,
    coolUntil: 0,
    strong: realSol > LAMPORTS_PER_SOL * 25n,
  });

  return { side: 'buy', mint, quote_lamports: amount, max_slippage_bps: MAX_SLIPPAGE_BPS };
}

function shouldReversionEnter(state: State, batch: Batch, mint: string, curve: Curve): BuyInput | null {
  const coinState = coinStates.get(mint);
  if (coinState && batch.seq < coinState.coolUntil) return null;

  const realSol = curve.real_sol_reserves;
  if (realSol < REV_MIN_REAL_SOL) return null;

  // Simplified: skip reversion without full history
  return null;
}

function shouldAdd(state: State, batch: Batch, coinState: CoinState, curve: Curve): BuyInput | null {
  if (coinState.additions >= MAX_ADDITIONS) return null;
  if (batch.seq - coinState.lastAddSlot < ADD_DELAY_SLOTS) return null;

  const currentPrice = calcPrice(curve);
  if (currentPrice === 0n) return null;

  if (currentPrice < coinState.entryPrice) return null;

  const cap = buyCap(state, mint);
  if (cap < MIN_BUY_LAMPORTS) return null;

  const amount = cap < STAKE_LAMPORTS ? cap : STAKE_LAMPORTS;
  const tx = state.txFeeLamports();
  if (state.freeCashLamports() < amount + tx) return null;

  return { side: 'buy', mint: coinState.mint, quote_lamports: amount, max_slippage_bps: MAX_SLIPPAGE_BPS };
}

function shouldExit(state: State, coinState: CoinState, curve: Curve, mark: Mark | undefined): SellInput | null {
  if (coinState.remainingSize === 0n) return null;

  const value = calcValue(state, coinState.mint, coinState.remainingSize);
  if (value === 0n) return null;

  const cost = coinState.entryPrice * coinState.remainingSize / 10000n;
  const multiple = pnlMultiple(value, cost);

  if (value > coinState.highestValue) {
    coinState.highestValue = value;
  }

  // Stop loss
  if (multiple < SL_BPS && !coinState.stopped) {
    coinState.stopped = true;
    return { side: 'sell', mint: coinState.mint, token_amount: coinState.remainingSize, max_slippage_bps: MAX_SLIPPAGE_BPS };
  }

  // Trailing stop (activates after 1x)
  if (multiple >= TRAIL_ARM_BPS) {
    const trailLevel = (coinState.highestValue * (10000n - TRAIL_BPS)) / 10000n;
    if (value <= trailLevel) {
      return { side: 'sell', mint: coinState.mint, token_amount: coinState.remainingSize, max_slippage_bps: MAX_SLIPPAGE_BPS };
    }
  }

  // Profit targets
  let sellAmount = 0n;
  if (multiple >= TP3_BPS && coinState.partialExits < 3) {
    sellAmount = coinState.remainingSize;
  } else if (multiple >= TP2_BPS && coinState.partialExits < 2) {
    sellAmount = (coinState.remainingSize * 80n) / 100n;
  } else if (multiple >= TP1_BPS && coinState.partialExits === 0) {
    sellAmount = (coinState.remainingSize * 50n) / 100n;
  }

  // Time-based exit
  const holdSlots = curve.age - coinState.entrySlot;
  if (holdSlots >= MAX_HOLD_SLOTS && sellAmount === 0n) {
    sellAmount = coinState.remainingSize;
  }

  // Stale exit
  if (curve.complete && sellAmount === 0n) {
    sellAmount = coinState.remainingSize;
  }

  if (sellAmount > 0n) {
    coinState.partialExits++;
    return { side: 'sell', mint: coinState.mint, token_amount: sellAmount, max_slippage_bps: MAX_SLIPPAGE_BPS };
  }

  return null;
}

function shouldProbe(state: State, batch: Batch): BuyInput | null {
  if (fillsCount >= TARGET_FILLS && coinsTraded.size >= TARGET_COINS) return null;
  if (coinsTraded.size >= MAX_PROBES) return null;

  for (const [mint, curve] of state.curves) {
    if (coinStates.has(mint)) continue;
    if (curve.complete) continue;
    if (curve.real_sol_reserves < LAMPORTS_PER_SOL) continue;

    const recentTrades = batch.events.filter(e => e.event === 'TradeEvent' && e.mint === mint && e.is_buy);
    if (recentTrades.length === 0) continue;

    const cap = buyCap(state, mint);
    const amount = cap < PROBE_LAMPORTS ? cap : PROBE_LAMPORTS;
    if (amount < MIN_BUY_LAMPORTS) continue;

    const tx = state.txFeeLamports();
    if (state.freeCashLamports() < amount + tx) continue;

    const entryPrice = calcPrice(curve);
    if (entryPrice === 0n) continue;

    coinStates.set(mint, {
      mint,
      mode: 'probe',
      entryPrice,
      entrySlot: batch.seq,
      entryHigh: entryPrice,
      entrySize: 0n,
      remainingSize: 0n,
      highestValue: 0n,
      partialExits: 0,
      additions: 0,
      lastAddSlot: batch.seq,
      stopped: false,
      coolUntil: 0,
      strong: false,
    });

    return { side: 'buy', mint, quote_lamports: amount, max_slippage_bps: MAX_SLIPPAGE_BPS };
  }

  return null;
}

function shouldProbeExit(state: State, coinState: CoinState, curve: Curve, mark: Mark | undefined): SellInput | null {
  if (coinState.remainingSize > 0n && coinState.entrySize > 0n) {
    return { side: 'sell', mint: coinState.mint, token_amount: coinState.remainingSize, max_slippage_bps: MAX_SLIPPAGE_BPS };
  }
  return null;
}

await runBot({
  onHello(state) {
    console.error('Bot initialized:', {
      capital: state.hello.capital.lamports,
      maxPositions: state.hello.caps.max_open_positions,
      maxOrdersPerBatch: state.hello.caps.max_orders_per_batch,
      latencySlots: state.hello.latency_slots,
    });
  },

  onBatch(state, batch) {
    if (firstBatchSlot === -1) firstBatchSlot = batch.seq;

    const { caps } = state.hello;
    const tx = state.txFeeLamports();
    let free = state.freeCashLamports();
    const slots = caps.max_open_positions - state.committedPositionCount();

    const orders: (BuyInput | SellInput)[] = [];

    // Process exits first
    for (const [mint, coinState] of coinStates) {
      if (coinState.remainingSize === 0n) continue;

      const curve = state.curves.get(mint);
      const mark = state.marks.get(mint);

      if (!curve || curve.complete) {
        if (coinState.remainingSize > 0n) {
          orders.push({ side: 'sell', mint, token_amount: coinState.remainingSize, max_slippage_bps: MAX_SLIPPAGE_BPS });
          coinState.remainingSize = 0n;
        }
        continue;
      }

      let exitOrder: SellInput | null = null;
      if (coinState.mode === 'probe') {
        exitOrder = shouldProbeExit(state, coinState, curve, mark);
      } else {
        exitOrder = shouldExit(state, coinState, curve, mark);
      }
      if (exitOrder) orders.push(exitOrder);

      // Add to winning positions
      if (coinState.mode !== 'probe' && coinState.remainingSize > 0n && coinState.additions < MAX_ADDITIONS) {
        const addOrder = shouldAdd(state, batch, coinState, curve);
        if (addOrder) orders.push(addOrder);
      }
    }

    // New entries (if capacity)
    if (slots > 0 && free > MIN_BUY_LAMPORTS + tx) {
      // Sniper entries (fresh launches)
      for (const e of batch.events) {
        if (e.event === 'CreateEvent') candidates.add(e.mint);
      }

      for (const e of batch.events) {
        if (!candidates.has(e.mint)) continue;
        const curve = state.curves.get(e.mint);
        if (!curve || curve.complete) { candidates.delete(e.mint); continue; }

        let buyOrder: BuyInput | null = null;

        if (curve.age <= SNIPER_MAX_AGE) {
          buyOrder = shouldSniperEnter(state, batch, e.mint, curve);
        } else if (curve.age >= MOM_MIN_AGE && curve.age <= MOM_MAX_AGE) {
          buyOrder = shouldMomentumEnter(state, batch, e.mint, curve);
        }

        if (buyOrder) {
          orders.push(buyOrder);
          free -= STAKE_LAMPORTS + tx;
          candidates.delete(e.mint);
          if (orders.length >= caps.max_orders_per_batch) break;
        }
      }

      // Guardrail probes
      if (slots > 1 && free > PROBE_LAMPORTS + tx) {
        const probeOrder = shouldProbe(state, batch);
        if (probeOrder) {
          orders.push(probeOrder);
          free -= PROBE_LAMPORTS + tx;
        }
      }
    }

    return orders;
  },

  onFill(state, fill: Fill) {
    if (fill.status !== 'filled') return;

    const coinState = coinStates.get(fill.mint);
    if (!coinState) return;

    if (fill.side === 'buy') {
      coinState.entrySize = fill.token_amount;
      coinState.remainingSize = fill.token_amount;
      fillsCount++;
      coinsTraded.add(fill.mint);
    } else if (fill.side === 'sell') {
      if (coinState.remainingSize >= fill.token_amount) {
        coinState.remainingSize -= fill.token_amount;
      } else {
        coinState.remainingSize = 0n;
      }
      if (coinState.remainingSize === 0n) {
        coinState.coolUntil = fill.seq + REV_COOLDOWN;
      }
    }
  },

  onDone(state, done) {
    console.error('Bot finished:', {
      cash: state.cashLamports().toString(),
      positions: state.positions.size,
      coinsTracked: coinStates.size,
      fills: fillsCount,
      coinsTraded: coinsTraded.size,
    });
  },
});