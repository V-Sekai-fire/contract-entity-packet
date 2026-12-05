import EntityPacket.Classes
import EntityPacket.Gen

namespace EntityPacket

/-! # The island heartbeat: command type 1

A node that steps an island says so to every session it holds, several times a second: which zone,
under which lease (the node that owns it and the lease's epoch), and how far the island has got.
A client that stops hearing it for a zone knows the authority is gone before a frame could tell
it, and a client that hears a higher epoch knows the island has a new owner.

A node sends an island's heartbeat for tick T before that tick's frames, and its `tick` is T's
stamp: the island's HLC for T (`IslandClock.lean`), the word that T's frames carry. It sends one on
the first tick it steps the island, so a receiver hears an epoch before the frames stamped under
it. The network can still lose or reorder a heartbeat, so no receiver rule depends on this
order.

It is a `command` packet, so it is the same hundred bytes as every frame and is told apart by the
class byte, not by its length. The five fields fill data run A exactly and every other byte is
zero. `gid` stays 0, which names no entity, so a receiver that does not know command type 1 drops
it without reading on. -/

/-- The command types: the low 16 bits of a command's `subIndex`. Never reuse or renumber one. -/
def COMMAND_ISLAND_HEARTBEAT : UInt32 := 1

/-- What a heartbeat says. `owner` is the node that holds the island's lease and `epoch` the lease's
    fence token. Both are 64 bits in the lease, so the owner cannot ride the 24 owner bits of
    `classOwner`. `tick` is the stamp of the island tick T that the heartbeat is sent for, before
    T's frames, which carry the same stamp. `durableTick` is the stamp of the last tick the node
    committed, which is never above `tick`. Both are the island's `Hlc` words (`IslandClock.lean`).
    -/
structure IslandHeartbeat where
  zone : UInt32
  owner : UInt64
  epoch : UInt64
  tick : UInt64
  durableTick : UInt64
  deriving DecidableEq, Repr

def HEARTBEAT_OFF_ZONE : Nat := COMMAND_DATA_A_OFF              -- one UInt32
def HEARTBEAT_OFF_OWNER : Nat := HEARTBEAT_OFF_ZONE + 4         -- one UInt64
def HEARTBEAT_OFF_EPOCH : Nat := HEARTBEAT_OFF_OWNER + 8        -- one UInt64
def HEARTBEAT_OFF_TICK : Nat := HEARTBEAT_OFF_EPOCH + 8         -- one UInt64
def HEARTBEAT_OFF_DURABLE_TICK : Nat := HEARTBEAT_OFF_TICK + 8  -- one UInt64
/-- The bytes of the command data a heartbeat uses: all of run A. -/
def HEARTBEAT_USED : Nat := HEARTBEAT_OFF_DURABLE_TICK + 8 - COMMAND_DATA_A_OFF

/-- A heartbeat's `classOwner`: the command class, and no owner in the 24 bits. -/
def HEARTBEAT_CLASS_OWNER : UInt32 := Class.command.toByte.toUInt32 <<< 24
/-- A heartbeat's `subIndex`: the bytes it uses, then its type. -/
def HEARTBEAT_SUB_INDEX : UInt32 := (HEARTBEAT_USED.toUInt32 <<< 16) ||| COMMAND_ISLAND_HEARTBEAT

-- Written down, not derived: these numbers are on the wire, so a change to one must fail the build.
#guard [HEARTBEAT_OFF_ZONE, HEARTBEAT_OFF_OWNER, HEARTBEAT_OFF_EPOCH, HEARTBEAT_OFF_TICK,
  HEARTBEAT_OFF_DURABLE_TICK] == [4, 8, 16, 24, 32]
#guard HEARTBEAT_USED == COMMAND_DATA_A_LEN
#guard HEARTBEAT_CLASS_OWNER == 0x80000000
#guard HEARTBEAT_SUB_INDEX == 0x00240001
#guard splitClassOwner HEARTBEAT_CLASS_OWNER == some (.command, 0)
#guard commandSubIndex COMMAND_ISLAND_HEARTBEAT HEARTBEAT_USED.toUInt32 == some HEARTBEAT_SUB_INDEX

/-- The hundred bytes of a heartbeat. Every byte the fields do not use is zero. -/
def encodeHeartbeat (h : IslandHeartbeat) : Bytes := Id.run do
  let mut b : Bytes := Array.replicate SIZE 0
  b := putU32 b HEARTBEAT_OFF_ZONE h.zone
  b := putU64 b HEARTBEAT_OFF_OWNER h.owner
  b := putU64 b HEARTBEAT_OFF_EPOCH h.epoch
  b := putU64 b HEARTBEAT_OFF_TICK h.tick
  b := putU64 b HEARTBEAT_OFF_DURABLE_TICK h.durableTick
  b := putU32 b OFF_CLASS_OWNER HEARTBEAT_CLASS_OWNER
  b := putU32 b OFF_SUB_INDEX HEARTBEAT_SUB_INDEX
  return b

/-- The five fields at their offsets, whatever the rest of `b` says. -/
def readHeartbeatFields (b : Bytes) : IslandHeartbeat :=
  { zone := getU32 b HEARTBEAT_OFF_ZONE, owner := getU64 b HEARTBEAT_OFF_OWNER,
    epoch := getU64 b HEARTBEAT_OFF_EPOCH, tick := getU64 b HEARTBEAT_OFF_TICK,
    durableTick := getU64 b HEARTBEAT_OFF_DURABLE_TICK }

/-- The heartbeat in `b`, or `none` when `b` is not one: not exactly `SIZE` bytes, a class byte
    other than `command`, or another `subIndex`. The class byte comes first, because `subIndex`
    means something else in every other class: netphysd puts a prop's zone there. `gid`, `hlc`, the
    owner bits, run B and the reserved tail are not read. -/
def decodeHeartbeat (b : Bytes) : Option IslandHeartbeat :=
  if b.size == SIZE && getU32 b OFF_CLASS_OWNER >>> 24 == Class.command.toByte.toUInt32
      && getU32 b OFF_SUB_INDEX == HEARTBEAT_SUB_INDEX then
    some (readHeartbeatFields b)
  else none

/-- A heartbeat from a seed, for the golden vectors and the sweep in `heartbeat_check`. Seed 0 is
    every field zero and seed 1 every field at its largest. The others put a different number in
    each field, so a reader that swaps two offsets reads the wrong one; `heartbeat_check` holds the
    golden seeds to that. -/
def mkHeartbeat (n : Nat) : IslandHeartbeat :=
  if n == 0 then ⟨0, 0, 0, 0, 0⟩
  else if n == 1 then
    ⟨0xFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF⟩
  else
    let w : Nat → Nat := fun k =>
      ((n * 0x9E3779B97F4A7C15 + k * 0xBF58476D1CE4E5B9) % 18446744073709551616) >>> ((n * (k + 3)) % 40)
    ⟨UInt32.ofNat (w 0), UInt64.ofNat (w 1), UInt64.ofNat (w 2), UInt64.ofNat (w 3), UInt64.ofNat (w 4)⟩

/-- The heartbeat the README and the consumers show: zone 7777, owner 3, epoch 2, tick 1000. -/
def EXAMPLE_HEARTBEAT : IslandHeartbeat := ⟨7777, 3, 2, 1000, 1000⟩

#guard decodeHeartbeat (encodeHeartbeat EXAMPLE_HEARTBEAT) == some EXAMPLE_HEARTBEAT
#guard hex (encodeHeartbeat EXAMPLE_HEARTBEAT) ==
  "00000000611e000003000000000000000200000000000000e803000000000000e8030000000000000000000000000000" ++
  "00000080010024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

end EntityPacket
