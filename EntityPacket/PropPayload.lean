import EntityPacket.Classes
import EntityPacket.Gen

namespace EntityPacket

/-! # The prop payload: what changes every tick

A prop's payload, bytes 62-97, carries only what changes from tick to tick: the prop's angular
velocity and the tick its pose belongs to. A prop's mesh and scale do not change from tick to tick,
so they are not in the payload; no message carries them yet, and a later catalog or spawn message
will. The other 22 payload bytes are reserved: senders write zero and receivers ignore them, so a
later field can use them.

The tick comes from one of two clocks, by direction, and the two are never compared:

* A STATE frame, from the authority, carries the tick whose committed state its pose is, as the
  island's hybrid logical clock for that tick: an `Hlc` word, the same word as the island
  heartbeat's `tick` for that tick (`Heartbeat.lean`). `IslandClock.lean` says how a host stamps
  it, and a stamp is never 0. A receiver keeps the newest tick for each (zone, gid) and drops a
  frame whose tick is strictly lower. While the island has a lease, the island sends a frame only
  after the frame's tick is committed, and its tick never goes down: a node that starts to host the
  island, by claim, merge, replica promotion, resume or seed restart, reads the island's last
  committed HLC with its durable tick and applies `Hlc.recv` to it before its first stamp. With no
  lease, the stamp comes from `Hlc.send` over the node's clock. After a store wipe, the island has
  no committed HLC, which reads as 0, so a host whose clock is behind can stamp lower than before.
  So a receiver forgets the ticks it keeps when it reconnects, and when it accepts a lower epoch
  for the zone.
* A push, from a page, carries the page's own tick: 64 a second from page load, starting at 1 and
  never going down. The authority keeps the newest tick it has applied from each session for each
  gid, drops a push whose tick is strictly lower, and forgets the kept tick when the session grabs
  or takes the gid. Tick 0 means the push is not stamped: the authority never drops it for its tick,
  orders and spaces it by its arrival as before pushes carried a tick, and does not change the kept
  tick.

Both readers drop only a strictly lower tick. A sender that does not stamp the tick yet writes 0 in
every packet, so its receiver behaves as it did before the field existed, and either side can change
first. -/

/-- Angular velocity codes per radian per second. A code is a rotation-vector rate, so ±32767 is
    about ±32 rad/s, to 1/1024 rad/s. -/
def ANG_VEL_PER_RAD_PER_SECOND : Nat := 1024

def PROP_OFF_ANG_VEL : Nat := PAYLOAD_OFFSET     -- three Int16, 2 apart
def PROP_OFF_TICK : Nat := PROP_OFF_ANG_VEL + 6  -- one UInt64
/-- The first reserved byte of a prop's payload. The reserved bytes run to the end of the payload. -/
def PROP_OFF_RESERVED : Nat := PROP_OFF_TICK + 8
/-- The payload bytes a prop uses. -/
def PROP_USED : Nat := PROP_OFF_RESERVED - PAYLOAD_OFFSET
def PROP_RESERVED_LEN : Nat := PAYLOAD_LEN - PROP_USED

-- Written down, not derived: these numbers are on the wire, so a change to one must fail the build.
#guard [PROP_OFF_ANG_VEL, PROP_OFF_TICK, PROP_OFF_RESERVED] == [62, 68, 76]
#guard PROP_USED == 14 && PROP_RESERVED_LEN == 22
#guard PROP_OFF_RESERVED + PROP_RESERVED_LEN == OFF_RESERVED
#guard ANG_VEL_PER_RAD_PER_SECOND == 1024

/-- What a prop's payload says: the angular velocity codes about x, y and z, and the tick. -/
structure PropPayload where
  angVel : Int16 × Int16 × Int16
  tick : UInt64
  deriving DecidableEq, Repr

/-- The 36 bytes of a prop's payload, for `Packet.payload`: the fields at their offsets and the
    reserved bytes zero. -/
def propPayloadBytes (p : PropPayload) : Bytes := Id.run do
  let inPayload (off : Nat) : Nat := off - PAYLOAD_OFFSET
  let mut b : Bytes := Array.replicate PAYLOAD_LEN 0
  b := putI16 b (inPayload PROP_OFF_ANG_VEL) p.angVel.1
  b := putI16 b (inPayload PROP_OFF_ANG_VEL + 2) p.angVel.2.1
  b := putI16 b (inPayload PROP_OFF_ANG_VEL + 4) p.angVel.2.2
  b := putU64 b (inPayload PROP_OFF_TICK) p.tick
  return b

/-- The two fields at their offsets in a whole packet, whatever the rest of `b` says. -/
def readPropFields (b : Bytes) : PropPayload :=
  { angVel := (getI16 b PROP_OFF_ANG_VEL, getI16 b (PROP_OFF_ANG_VEL + 2), getI16 b (PROP_OFF_ANG_VEL + 4))
    tick := getU64 b PROP_OFF_TICK }

/-- The payload of the prop in `b`, or `none` when `b` is not one: not exactly `SIZE` bytes, or a
    class byte other than `prop`. Every other class reads the payload its own way, a command's as
    its data. The reserved bytes are not read. -/
def readPropPayload (b : Bytes) : Option PropPayload :=
  if b.size == SIZE && getU32 b OFF_CLASS_OWNER >>> 24 == Class.prop.toByte.toUInt32 then
    some (readPropFields b)
  else none

/-- A payload from a seed, for the golden vectors and the sweep in `prop_payload_check`. Seed 0 is
    every field zero, seed 1 every bit set, and seed 2 the extremes of the angular velocity codes
    with the first tick a page stamps. The others put a different code on each axis, so a reader
    that swaps two offsets reads the wrong one; `prop_payload_check` holds the golden seeds to that. -/
def mkPropPayload (n : Nat) : PropPayload :=
  if n == 0 then ⟨(0, 0, 0), 0⟩
  else if n == 1 then ⟨(-1, -1, -1), 0xFFFFFFFFFFFFFFFF⟩
  else if n == 2 then ⟨(32767, Int16.ofInt (-32768), 1), 1⟩
  else
    let w : Nat → Nat := fun k =>
      ((n * 0x9E3779B97F4A7C15 + k * 0xBF58476D1CE4E5B9) % 18446744073709551616) >>> ((n * (k + 3)) % 40)
    let code (k : Nat) : Int16 := Int16.ofInt (Int.ofNat (w k % 65536) - 32768)
    ⟨(code 0, code 1, code 2), UInt64.ofNat (w 3)⟩

/-- A whole prop packet from a seed: `mk n` with the prop class, `mk n`'s owner bits and the payload
    of `mkPropPayload n`. -/
def propPacket (n : Nat) : Bytes :=
  let p := mk n
  encode { p with
    classOwner := (Class.prop.toByte.toUInt32 <<< 24) ||| (p.classOwner &&& 0xFFFFFF)
    payload := propPayloadBytes (mkPropPayload n) }

/-- The payload the README and the consumers show: 1 rad/s about x and -2 rad/s about y, at tick 1000. -/
def EXAMPLE_PROP_PAYLOAD : PropPayload := ⟨(1024, -2048, 0), 1000⟩

#guard readPropPayload (encode { mk 0 with
  classOwner := Class.prop.toByte.toUInt32 <<< 24, payload := propPayloadBytes EXAMPLE_PROP_PAYLOAD })
    == some EXAMPLE_PROP_PAYLOAD
#guard hex (propPayloadBytes EXAMPLE_PROP_PAYLOAD) ==
  "000400f80000" ++ "e803000000000000" ++ "00000000000000000000000000000000000000000000"

end EntityPacket
