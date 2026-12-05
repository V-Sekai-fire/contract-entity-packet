import EntityPacket.Hlc

namespace EntityPacket

/-! # The island clock: how a host stamps an island's ticks

An island's tick on the wire, in a STATE frame's payload (`PropPayload.lean`) and in the island
heartbeat (`Heartbeat.lean`), is the island's hybrid logical clock for that tick: an `Hlc` word
(`Hlc.lean`), not a count of steps. Physics never reads it, and the host keeps its own count of
steps. The difference of two stamps is not a number of steps.

A node moves an island's clock at two points only:

* A node that starts to host the island, by claim, merge, replica promotion, resume or seed
  restart, reads the island's last committed HLC with its durable tick and applies `Hlc.recv` to it
  before its first stamp (`resume`). It starts from no clock of its own for the island.
* When it stages a tick, it stamps the tick once, with `Hlc.send` over its own clock (`stamp`), and
  commits the stamp with the tick. A resend of the staged tick carries the same stamp.

So no host stamps a tick at or below a committed one, whatever its clock says. A host whose clock
is behind the committed milliseconds keeps them, and counts its ticks in the counter until its
clock passes them. When the counter would overflow, `Hlc` refuses to stamp, and the host stages no
tick until its clock passes the stamp's milliseconds. At 64 ticks a second, that takes a clock
about 17 minutes behind.

With no lease, a node has no committed HLC to read, so its stamps come from `Hlc.send` over its own
clock. After a store wipe, the island has no committed HLC, which reads as 0, so a host whose clock
is behind can stamp below the ticks that a receiver keeps. The receiver forgets them when it
accepts the lower epoch. When the epoch is not lower, it drops the new frames until the host's clock
passes the kept stamps, which takes as long as the host's clock is behind the clock that stamped
them. -/

namespace IslandClock

/-- The island's clock on a node that starts to host the island at its clock's `pt` milliseconds,
    from `committed`, the stamp of the island's last committed tick (`Hlc.zero` when there is
    none). `none` when the counter would overflow. -/
def resume (committed : Hlc) (pt : Nat) : Option Hlc := Hlc.recv Hlc.zero committed pt

/-- The stamp of the tick that a host stages at its clock's `pt` milliseconds, from the island's
    clock `clock`. The island's clock is the stamp after it. `none` when the counter would
    overflow. -/
def stamp (clock : Hlc) (pt : Nat) : Option Hlc := Hlc.send clock pt

/-- The two rules a host follows. `rules` are the contract's; the checks plant others. -/
structure Rules where
  resume : Hlc → Nat → Option Hlc
  stamp : Hlc → Nat → Option Hlc

def rules : Rules := ⟨resume, stamp⟩

/-- What happens to the island at one step of a schedule. -/
inductive Event where
  /-- A node starts to host the island: `resume`. -/
  | host
  /-- The host stages the island's next tick: `stamp`. -/
  | stage
  /-- The host sends the staged tick's commit again, after one whose outcome it does not know. -/
  | resend
  /-- The staged tick's commit lands. -/
  | commit
  /-- The store is wiped: the island has no committed tick and no host. -/
  | wipe
  deriving Repr, BEq, DecidableEq

def Event.name : Event → String
  | .host => "host"
  | .stage => "stage"
  | .resend => "resend"
  | .commit => "commit"
  | .wipe => "wipe"

/-- One step of a schedule: the node it happens on and that node's clock, in milliseconds. -/
structure Step where
  node : String
  event : Event
  pt : Nat
  deriving Repr

/-- The island between two steps. `clock` is its host's clock for it: `none` when no node hosts it,
    or when the host could not resume. `staged` is the stamp of the tick that the host staged and
    has not committed. `committed` is the stamp of the last committed tick, `Hlc.zero` when there
    is none. -/
structure State where
  clock : Option Hlc
  staged : Option Hlc
  committed : Hlc
  deriving Repr, BEq

/-- The state after `step`, and whether `Hlc` refused it: the counter would overflow, or the host
    has no clock for the island. -/
def next (r : Rules) (s : State) (step : Step) : State × Bool :=
  match step.event with
  | .host =>
    match r.resume s.committed step.pt with
    | some clock => ({ s with clock := some clock, staged := none }, false)
    | none => ({ s with clock := none, staged := none }, true)
  | .stage =>
    match s.clock.bind (r.stamp · step.pt) with
    | some stamped => ({ s with clock := some stamped, staged := some stamped }, false)
    | none => (s, true)
  | .resend => (s, false)
  | .commit =>
    match s.staged with
    | some stamped => ({ s with committed := stamped, staged := none }, false)
    | none => (s, false)
  | .wipe => (⟨none, none, Hlc.zero⟩, false)

/-- One row of a run: the step, the state before and after it, and whether `Hlc` refused it. -/
structure Row where
  step : Step
  before : State
  after : State
  refused : Bool

/-- A schedule: its name, the island's committed stamp when it starts, and its steps. -/
structure Case where
  name : String
  committed : Hlc
  steps : List Step

def run (r : Rules) (c : Case) : List Row := Id.run do
  let mut s : State := ⟨none, none, c.committed⟩
  let mut out : Array Row := #[]
  for step in c.steps do
    let (after, refused) := next r s step
    out := out.push ⟨step, s, after, refused⟩
    s := after
  return out.toList

/-- Where every golden schedule starts, in milliseconds since the Unix epoch. -/
def GOLDEN_START_MS : Nat := 1780000000000

/-- The golden schedules, in the order of `island_clock_golden.csv`. Ticks are 16 ms apart, close
    to 64 a second. -/
def goldenCases : List Case :=
  let t := GOLDEN_START_MS
  let stepOn (node : String) (event : Event) (pt : Nat) : Step := ⟨node, event, pt⟩
  let tick (node : String) (pt : Nat) : List Step := [stepOn node .stage pt, stepOn node .commit pt]
  [ -- One host on an empty store. The last stage comes before its clock has moved, so the counter
    -- orders it.
    ⟨"steady", Hlc.zero,
      [stepOn "A" .host t] ++ tick "A" (t + 16) ++ tick "A" (t + 32) ++ tick "A" (t + 32) ++
        tick "A" (t + 48)⟩,
    -- A commit whose outcome A does not know: both resends carry the staged stamp.
    ⟨"resend", Hlc.zero,
      [stepOn "A" .host t, stepOn "A" .stage (t + 16), stepOn "A" .resend (t + 21),
        stepOn "A" .resend (t + 26), stepOn "A" .commit (t + 26)] ++ tick "A" (t + 32)⟩,
    -- A restarts from the durable tick, and its clock has stepped back 2 s.
    ⟨"restart", Hlc.zero,
      [stepOn "A" .host t] ++ tick "A" (t + 16) ++ tick "A" (t + 32) ++
        [stepOn "A" .host (t - 1968)] ++ tick "A" (t - 1952) ++ tick "A" (t - 1936)⟩,
    -- B takes over from A, and B's clock is 500 ms behind A's. A's last stage never commits.
    ⟨"takeover-behind", Hlc.zero,
      [stepOn "A" .host t] ++ tick "A" (t + 16) ++ tick "A" (t + 32) ++
        [stepOn "A" .stage (t + 48), stepOn "B" .host (t - 420)] ++ tick "B" (t - 404) ++
        tick "B" (t - 388)⟩,
    -- B takes over from A, and B's clock is 300 ms ahead of A's.
    ⟨"takeover-ahead", Hlc.zero,
      [stepOn "A" .host t] ++ tick "A" (t + 16) ++ tick "A" (t + 32) ++
        [stepOn "B" .host (t + 352)] ++ tick "B" (t + 368)⟩,
    -- The store is wiped, and the next host's clock is 500 ms behind: it stamps below A.
    ⟨"wipe", Hlc.zero,
      [stepOn "A" .host t] ++ tick "A" (t + 16) ++ tick "A" (t + 32) ++
        [stepOn "store" .wipe 0, stepOn "B" .host (t - 452)] ++ tick "B" (t - 436)⟩,
    -- The committed counter is one short of full, and C's clock is about 18 minutes behind. C
    -- stages nothing until its clock passes the committed milliseconds.
    ⟨"counter-full", ⟨t, 65534⟩,
      [stepOn "C" .host (t - 1100000), stepOn "C" .stage (t - 1099984)] ++ tick "C" (t + 16)⟩,
    -- The committed counter is full: C cannot resume until its clock passes the committed
    -- milliseconds, and it resumes again then.
    ⟨"counter-full-on-host", ⟨t, 65535⟩,
      [stepOn "C" .host (t - 1100000), stepOn "C" .stage (t - 1099984),
        stepOn "C" .host (t + 16)] ++ tick "C" (t + 32)⟩ ]

end IslandClock
end EntityPacket
