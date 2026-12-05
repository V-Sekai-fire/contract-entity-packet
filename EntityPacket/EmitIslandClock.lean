import EntityPacket.IslandClock

namespace EntityPacket

/-! `island_clock_golden.csv`: every golden schedule of `IslandClock.lean`, one row per step, with
    the island before and after the step. A host replays a schedule from its first row's
    `committed_in` and must give each row's outputs. Stamps are `Hlc` words in decimal; an empty
    clock or staged stamp means none. `clock_out_ms` and `clock_out_counter` are `clock_out`
    unpacked, for reading. -/

def ISLAND_CLOCK_GOLDEN_HEADER : String :=
  "case,step,node,event,pt_ms,clock_in,committed_in,refused,clock_out,staged_out,committed_out," ++
    "clock_out_ms,clock_out_counter"

private def word (h : Hlc) : String := toString (Hlc.pack h).toNat

private def optionalWord : Option Hlc → String
  | some h => word h
  | none => ""

def islandClockGolden : String := Id.run do
  let mut out := ISLAND_CLOCK_GOLDEN_HEADER ++ "\n"
  for c in IslandClock.goldenCases do
    let mut index := 0
    for row in IslandClock.run IslandClock.rules c do
      let ms := (row.after.clock.map (fun h => toString h.l)).getD ""
      let counter := (row.after.clock.map (fun h => toString h.c)).getD ""
      let refused := if row.refused then "1" else "0"
      out := out ++ s!"{c.name},{index},{row.step.node},{row.step.event.name},{row.step.pt}," ++
        s!"{optionalWord row.before.clock},{word row.before.committed},{refused}," ++
        s!"{optionalWord row.after.clock},{optionalWord row.after.staged},{word row.after.committed}," ++
        s!"{ms},{counter}\n"
      index := index + 1
  return out

def islandClockGoldenRows : Nat := (IslandClock.goldenCases.map (·.steps.length)).foldl (· + ·) 0

end EntityPacket
