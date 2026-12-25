# contract-entity-packet

The Lean 4 source of truth for the fabric's fixed-size, all-integral entity packet, with property tests and emitted codecs.

## Layout

Bytes 0-3 `gid`, 4-27 position (three Int64, micrometres), 28-33 `vel` (three Int16 against `V_MAX_UM_PER_TICK`), 34-39 `accel` (three Int16 against `A_MAX_UM_PER_TICK2`, twice the velocity scale, micrometres per tick squared), 40-47 `hlc` (a traditional hybrid logical clock: 48 bits of milliseconds, 16 bits of counter), 48-51 `class_owner`, 52-55 `sub_index`, 56-61 `rot`, 62-97 payload (36 bytes), 98-99 reserved. Senders write zero to the reserved bytes and receivers ignore them. There is no version field: the dev stage has no backwards compatibility requirement.

## Classes

The top byte of `class_owner` is a class, and the low 24 bits are the owner. `EntityPacket/Classes.lean` lists the classes once; the C header and the Python module are emitted from that list. A byte that is not listed is not a class, and a receiver drops the packet.

| Byte | Class | What it is | `sub_index` |
|---|---|---|---|
| 0 | `unset` | never a real packet; a zeroed buffer | 0 |
| 1 | `avatar` | a player's avatar root | 0 |
| 2 | `tracked_part` | head, hands, hips of a player | the part |
| 4 | `prop` | a moving thing with a mesh; the payload holds what changes every tick (see Prop payload) | the part, 0 is the whole |
| 5 | `camera` | a camera | 0 |
| 6 | `light` | a light | 0 |
| 7 | `node` | a transform with nothing to draw | 0 |
| 128 | `command` | a command that fits in one packet | the command type |

3 was `persona`, a presence that is not a player. It told every receiver which participants are simulated, so it is retired. Numbers are not reused, so 3 stays empty.

The `command` class reads the packet differently, because a command has no position, velocity, acceleration or rotation. Its data is bytes 4-39 followed by bytes 56-97, read as one run of 78 bytes. `gid`, `hlc`, `class_owner`, `sub_index` and the reserved tail stay where they are. `sub_index` is split: the low 16 bits are the command type, the high 16 bits are how many bytes of the run are used. Anything larger goes to the chunk store and the run holds its digest.

The numbers are the contract: never reuse or renumber one, only append. The proofs show that a class survives its byte, that no byte has two readings, that class and owner survive the field for every 24 bit owner, and that an unlisted byte decodes to nothing. `#guard` lines pin the numbers so that renumbering one fails the build.

## Heartbeat

Command type 1 is the island heartbeat. A node that steps an island sends it to every session, several times a second. Its data fills run A: `zone` (u32 at 4), `owner` (u64 at 8, the node that holds the island's lease), `epoch` (u64 at 16, the lease's fence token), `tick` (u64 at 24, the island's HLC for the tick it is sent for) and `durable_tick` (u64 at 32, the island's HLC for the last tick committed). `class_owner` is 0x80000000, `sub_index` is 0x00240001, and every other byte is zero, `gid` included. A receiver reads the class byte, byte 51, before `sub_index`, because `sub_index` means something else in every other class. `EntityPacket/Heartbeat.lean` specifies it, and `entity_heartbeat.h`, `entity_heartbeat.mjs` and `heartbeat_golden.csv` are emitted from it.

A node sends an island's heartbeat for tick T before that tick's frames; `tick` is T's stamp, the word T's frames carry. It sends one on the first tick it steps the island, so a receiver hears an epoch before the frames stamped under it. The network can still lose or reorder a heartbeat, so no receiver rule depends on this order.

## Prop payload

A prop's payload holds only what changes every tick: `ang_vel` (three Int16 at 62, a rotation-vector rate, 1024 codes per rad/s) and `tick` (u64 at 68). Bytes 76-97 are reserved: senders write zero and receivers ignore them, so a later field can use them. A prop's mesh and scale do not change every tick, so they are not in the payload. No message carries them yet; a later catalog or spawn message will.

`tick` has one offset and two clocks, by direction, and the two are never compared:

- On a STATE frame from the authority, `tick` is the island's HLC for the tick whose committed state the pose is (see Island clock): the same word as the island heartbeat's `tick` for that tick. A stamp is never 0. A receiver keeps the newest tick for each (zone, gid) and drops a frame whose tick is strictly lower.
  - While the island has a lease, it sends a frame only after the frame's tick is committed, and its tick never goes down: a node that starts to host it, by claim, merge, replica promotion, resume or seed restart, reads the island's last committed HLC with its durable tick and applies `Hlc.recv` to it before its first stamp.
  - With no lease, the stamp comes from `Hlc.send` over the node's clock. After a store wipe, the island has no committed HLC, which reads as 0, so a host whose clock is behind can stamp lower than before. So a receiver forgets the ticks it keeps when it reconnects, and when it accepts a lower epoch for the zone.
- On a push from a page, `tick` is the page's own tick: 64 a second from page load, starting at 1 and never going down. The authority keeps the newest tick it has applied from each session for each gid, and drops a push whose tick is strictly lower. It forgets the kept tick when the session grabs or takes the gid.
  - Tick 0 means the push is not stamped. The authority never drops it for its tick: it orders and spaces it by its arrival, as before pushes carried a tick, and the kept tick does not change.

Both readers drop only a strictly lower tick. A sender that does not stamp `tick` yet writes 0 in every packet, so its receiver behaves as it did before the field existed, and either side can change first. `EntityPacket/PropPayload.lean` specifies it, and `entity_prop_payload.h`, `entity_prop_payload.mjs` and `prop_payload_golden.csv` are emitted from it.

## Island clock

An island's tick, on a STATE frame and in the heartbeat's `tick` and `durable_tick`, is the island's hybrid logical clock for that tick: a word in the format of `hlc`, 48 bits of milliseconds and 16 bits of counter. It is not a count of steps. Physics never reads it, and the difference of two stamps is not a number of steps.

- When a host stages a tick, it stamps the tick once, with `Hlc.send` over its own clock, and commits the stamp with the tick. A resend of the staged tick carries the same stamp.
- A node that starts to host the island, by claim, merge, replica promotion, resume or seed restart, reads the island's last committed HLC with its durable tick and applies `Hlc.recv` to it before its first stamp.

So no host stamps a tick at or below a committed one, whatever its clock says. A host whose clock is behind the committed milliseconds keeps them, and counts its ticks in the counter until its clock passes them. When the counter would overflow, `Hlc` refuses to stamp, and the host stages no tick until its clock passes the stamp's milliseconds. At 64 ticks a second, that takes a clock about 17 minutes behind.

With no lease, the stamp comes from `Hlc.send` over the node's clock. After a store wipe, the island has no committed HLC, which reads as 0, so a host whose clock is behind can stamp below the ticks that a receiver keeps. The receiver forgets them when it accepts the lower epoch. When the epoch is not lower, it drops the new frames until the host's clock passes the kept stamps, which takes as long as the host's clock is behind the clock that stamped them.

`EntityPacket/IslandClock.lean` specifies it. `island_clock_golden.csv` is emitted from its schedules: a restart whose clock stepped back, takeovers by a node whose clock is behind and one whose clock is ahead, a resend, a store wipe, and a full counter. Each row gives a step's inputs and outputs, so a host can replay them. `lake exe island_clock_check` runs its properties on those schedules and on 2000 random ones.

## What it is for

The packet carries no floats, so Lean models it exactly and Plausible roundtrip properties find codec gaps without an engine rebuild. `EntityPacket/Codec.lean` names each offset once; the encoder, the decoder and the C and Python emitters all read it. The emitted `xr_grid_entity_packet.h` and `xr_grid_entity_packet.py` are committed so a repository that vendors this one gets a codec without running Lean. Edit `Codec.lean` and replace them with what `packet_emit` writes rather than editing either by hand. `packet_golden.csv` and `packet_golden_full.csv` are committed the same way: 64 known packets as hex, the second with a column for every field, checked by `lake exe golden_check`.

## Prediction kernel

`EntityPacket/Predict.lean` is a dead-reckoning kernel in whole numbers: the Makima curve through the `vel` samples of an acked snapshot at ticks L-2, L-1 and L and the packet's own at L+lag, summed over the lag, in micrometres. `entity_predict.h` is emitted from it, with 128 bit products. It does not change the wire. A decoder that uses it holds three acked snapshots of `vel` per entity per client. `lake exe predict_check` runs its properties.

`EntityPacket/PredictRot.lean` predicts `rot` the same way: Godot's spherical makima through the newest four orientation samples and the ticks between them, in whole numbers, with CORDIC for the angles. `entity_predict.h` carries it as `xr_predict_rot_codes`, and `entity_predict_rot.mjs` carries it as JavaScript: BigInt, with its two CORDIC loops on Numbers, which `EntityPacket/PredictRotBound.lean` proves exact for every input. `entity_predict_rot_bigint.mjs` is the same kernel all in BigInt, kept as its reference. All three are emitted from the one Lean file, and `predict_rot_golden.csv` holds each to its codes. `lake exe rot_predict_check` runs its properties and measures it against Godot's Float makima.

## Build, test and emit

```sh
lake exe packet_demo
lake exe packet_emit
```

`VERIFY.md` holds the differentials that keep the C codec, the Python codec and the engine in agreement with this specification.

## Licence

MIT; see `LICENSE`.
