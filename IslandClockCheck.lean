import EntityPacket.IslandClock
open EntityPacket
open EntityPacket.IslandClock

/-- The island clock's properties, on the golden schedules and on a deterministic sweep of random
    ones: every stamp a host stages is above the island's committed stamp, and is not behind the
    host's clock. The controls are hosts with one planted defect each.
    `island_clock_check plant-raw-clock` runs the same properties against a host that does not
    receive the committed stamp, so that its first stamp comes from its raw clock, and
    `island_clock_check plant-counter` against a host whose stamp counts its steps from 0. Each must
    fail, or the properties prove nothing. -/

def SWEEP : Nat := 2000

/-- Planted defect: a host that starts from its raw clock, without `Hlc.recv`. -/
def rawClock : Rules := ⟨fun _ _ => some Hlc.zero, stamp⟩

/-- Planted defect: a stamp that counts the host's steps from 0. -/
def counter : Rules := ⟨fun _ _ => some Hlc.zero, fun clock _ => some ⟨0, clock.c + 1⟩⟩

/-- What is wrong with a stage that stamped, if anything. -/
def fault (row : Row) : Option String :=
  match row.step.event, row.after.staged, row.refused with
  | .stage, some stamped, false =>
    if !Hlc.lt row.before.committed stamped then
      some s!"{row.step.node} stamped {repr stamped} at {row.step.pt}, not above the committed {repr row.before.committed}"
    else if stamped.l < row.step.pt then
      some s!"{row.step.node} stamped {repr stamped}, behind its clock {row.step.pt}"
    else none
  | _, _, _ => none

def faultsOf (r : Rules) (c : Case) : List String :=
  ((run r c).filterMap fault).map (s!"{c.name}: " ++ ·)

def NODES : Array String := #["A", "B", "C"]

private def nextSeed (s : Nat) : Nat :=
  (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616

/-- A random schedule: three nodes whose clocks are up to 3 s apart, and 48 rounds 16 ms apart. A
    round stages a tick and commits it, sometimes after a resend. Now and then another node takes
    over, or the host restarts, and the new host's clock may have stepped back up to 2.5 s. Half of
    those leave a stage that never commits, and a few wipe the store first. -/
def sweepCase (seed : Nat) : Case := Id.run do
  let mut s := nextSeed (seed + 1)
  let mut offsets : Array Int := #[]
  for _ in [0:3] do
    s := nextSeed s
    offsets := offsets.push (Int.ofNat ((s >>> 20) % 6001) - 3000)
  let clockOf (offsets : Array Int) (node now : Nat) : Nat := (Int.ofNat now + offsets[node]!).toNat
  let mut now := GOLDEN_START_MS
  let mut host := 0
  let mut steps : Array Step := #[⟨NODES[host]!, .host, clockOf offsets host now⟩]
  for _ in [0:48] do
    now := now + 16
    s := nextSeed s
    let roll := (s >>> 33) % 100
    if roll < 8 then
      if roll < 4 then
        steps := steps.push ⟨NODES[host]!, .stage, clockOf offsets host now⟩
      if roll == 0 then
        steps := steps.push ⟨"store", .wipe, 0⟩
      s := nextSeed s
      host := (s >>> 33) % 3
      if roll % 2 == 1 then
        s := nextSeed s
        offsets := offsets.set! host (offsets[host]! - Int.ofNat ((s >>> 33) % 2501))
      steps := steps.push ⟨NODES[host]!, .host, clockOf offsets host (now + 4)⟩
    else
      steps := steps.push ⟨NODES[host]!, .stage, clockOf offsets host now⟩
      if roll < 20 then
        steps := steps.push ⟨NODES[host]!, .resend, clockOf offsets host (now + 5)⟩
      steps := steps.push ⟨NODES[host]!, .commit, clockOf offsets host (now + 8)⟩
  return ⟨s!"sweep {seed}", Hlc.zero, steps.toList⟩

/-- The golden schedules on which `r` stamps a fault. -/
def catching (r : Rules) : List String :=
  (goldenCases.filter (fun c => !(faultsOf r c).isEmpty)).map (·.name)

def main (args : List String) : IO UInt32 := do
  let planted : Option (String × Rules) :=
    if args.contains "plant-raw-clock" then
      some ("a host that stamps from its raw clock, without Hlc.recv", rawClock)
    else if args.contains "plant-counter" then some ("a stamp that counts steps from 0", counter)
    else none
  let r := (planted.map (·.2)).getD rules
  let sweep := (List.range SWEEP).map sweepCase
  let cases := goldenCases ++ sweep
  let faults := cases.flatMap (faultsOf r)
  let stamps := (cases.flatMap (run r)).filter (fun row => row.step.event == .stage && !row.refused)
  let refusals := (cases.flatMap (run r)).filter (·.refused)
  if let some (what, _) := planted then
    IO.println s!"island_clock_check: planted {what}"
  unless faults.isEmpty do
    for f in faults.take 5 do IO.eprintln s!"island_clock_check: FAIL {f}"
    IO.eprintln s!"island_clock_check: FAIL {faults.length} faulty stamps of {stamps.length}"
    return 1
  -- The controls: each planted host is caught on the restart and on the takeover whose clock is
  -- behind, the schedules that `Hlc.recv` is for.
  for (name, plant) in [("the raw clock", rawClock), ("the counter", counter)] do
    let caught := catching plant
    unless caught.contains "restart" && caught.contains "takeover-behind" do
      IO.eprintln s!"island_clock_check: FAIL {name} was NOT caught on restart and takeover-behind, so the properties prove nothing (caught on {caught})"
      return 1
    IO.println s!"island_clock_check: {name} is caught on {caught}"
  IO.println s!"island_clock_check: PASS ({goldenCases.length} golden and {SWEEP} sweep schedules, {stamps.length} stamps above the committed one and not behind the clock, {refusals.length} refused)"
  return 0
