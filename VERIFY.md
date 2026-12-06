# Verifying the packet

Moved out of `README.md` when the forty-line rule went in. The README states the layout; this
page is how you check that everything downstream still agrees with it.

```sh
lake exe packet_demo    # Plausible roundtrip + size, 50000-vector sweep
lake exe packet_emit    # writes packet_golden.csv and the C and Python codecs

# the committed copies must be the ones the emitter writes
diff packet_golden.csv build/packet_golden.csv
diff packet_golden_full.csv build/packet_golden_full.csv
diff xr_grid_entity_packet.h build/xr_grid_entity_packet.h
diff xr_grid_entity_packet.py build/xr_grid_entity_packet.py
diff entity_predict.h build/entity_predict.h
diff entity_predict_rot.mjs build/entity_predict_rot.mjs
diff entity_predict_rot_bigint.mjs build/entity_predict_rot_bigint.mjs
diff predict_golden.csv build/predict_golden.csv
diff predict_rot_golden.csv build/predict_rot_golden.csv
diff entity_heartbeat.h build/entity_heartbeat.h
diff entity_heartbeat.mjs build/entity_heartbeat.mjs
diff heartbeat_golden.csv build/heartbeat_golden.csv
diff entity_prop_payload.h build/entity_prop_payload.h
diff entity_prop_payload.mjs build/entity_prop_payload.mjs
diff prop_payload_golden.csv build/prop_payload_golden.csv
diff entity_telemetry.h build/entity_telemetry.h
diff entity_telemetry.mjs build/entity_telemetry.mjs
diff telemetry_golden.csv build/telemetry_golden.csv
diff telemetry_registry.csv build/telemetry_registry.csv
diff telemetry_derive_golden.csv build/telemetry_derive_golden.csv

# differential: the C the emitter wrote must produce the Lean bytes
cc -std=c11 -I build test/golden.c -o build/golden
./build/golden build/packet_golden.csv     # PACKET DIFFERENTIAL PASS

# every field of every golden row: decode the hex, compare, encode back
lake exe golden_check                      # golden_check: PASS
lake exe golden_check plant                # must fail: one bit flipped in row 0

# the island heartbeat: properties, then the C and JavaScript against the Lean bytes
lake exe heartbeat_check                   # heartbeat_check: PASS
lake exe heartbeat_check plant             # must fail: a decoder that trusts sub_index alone
cc -std=c11 -I build test/heartbeat_golden.c -o build/heartbeat_golden
./build/heartbeat_golden build/heartbeat_golden.csv
node test/heartbeat_golden.mjs build/entity_heartbeat.mjs build/heartbeat_golden.csv

# a prop's payload: properties, then the C and JavaScript against the Lean bytes
lake exe prop_payload_check                # prop_payload_check: PASS
lake exe prop_payload_check plant          # must fail: a reader that skips the class byte
lake exe prop_payload_check plant-reserved # must fail: a reader that refuses a set reserved byte
cc -std=c11 -I build test/prop_payload_golden.c -o build/prop_payload_golden
./build/prop_payload_golden build/prop_payload_golden.csv
node test/prop_payload_golden.mjs build/entity_prop_payload.mjs build/prop_payload_golden.csv

# telemetry: properties, six planted decoders, then the C and JavaScript against the Lean bytes
lake exe telemetry_check                   # telemetry_check: PASS
lake exe telemetry_check plant-padding     # must fail; also plant-size, -class-owner, -sub-index, -kind, -values
cc -std=c11 -I build test/telemetry_golden.c -o build/telemetry_golden
./build/telemetry_golden build/telemetry_golden.csv build/telemetry_registry.csv build/telemetry_derive_golden.csv build/heartbeat_golden.csv
node test/telemetry_golden.mjs build/entity_telemetry.mjs build/telemetry_golden.csv build/telemetry_registry.csv build/telemetry_derive_golden.csv build/heartbeat_golden.csv

# the prediction kernels: properties, then the C and JavaScript against the Lean numbers
lake exe predict_check                     # predict_check: PASS
lake exe rot_predict_check                 # rot_predict_check: PASS
lake exe rot_predict_check plant           # must fail: the output codes floor
cc -std=c11 -I build test/predict_golden.c -o build/predict_golden
./build/predict_golden build/predict_golden.csv
cc -std=c11 -I build test/predict_rot_golden.c -o build/predict_rot_golden
./build/predict_rot_golden build/predict_rot_golden.csv
node test/predict_rot_golden.mjs build/entity_predict_rot.mjs build/predict_rot_golden.csv
node test/predict_rot_golden.mjs build/entity_predict_rot_bigint.mjs build/predict_rot_golden.csv

# the Number CORDIC of entity_predict_rot.mjs: the bound, then C, Number and BigInt on 20000 rows
lake env lean test/predict_rot_proved.lean  # five theorems, none on sorry or native_decide
./build/predict_rot_golden build/predict_rot_sweep.csv
node test/predict_rot_golden.mjs build/entity_predict_rot.mjs build/predict_rot_sweep.csv
node test/predict_rot_golden.mjs build/entity_predict_rot_bigint.mjs build/predict_rot_sweep.csv
node test/predict_rot_guard.mjs build/entity_predict_rot.mjs build/entity_predict_rot_bigint.mjs
node test/predict_rot_bench.mjs build/predict_rot_golden.csv build/entity_predict_rot.mjs build/entity_predict_rot_bigint.mjs

# differential: the engine's C++ XRGridEntityPacket.decode must match
godot --headless --script packet_diff.gd   # PACKET DIFFERENTIAL PASS

# differential: the Python the emitter wrote, run where it is vendored
cd ../../1-transport/ingest-python && pixi run check   # 64/64
```

Last run: Plausible clean, 50000/50000 roundtrip, the C++ decode matching the spec on 64
golden vectors, and the emitted C and Python encoders each matching all 64 byte for byte.

The two differentials are the point rather than the roundtrip. A roundtrip closing proves the
encoder and decoder here are inverses of each other; it says nothing about whether the engine
that has to read these bytes agrees. Assert the property where it is consumed.

## Golden rows with every field

`packet_golden.csv` lists the position, velocity and acceleration of each packet and two payload bytes. Other repositories read it by column position, so its columns and its 64 rows do not change. `packet_golden_full.csv` is a second file from the same run of `packet_emit`, with the same 64 packets in the same order and the same `hex`, and one column for every field of `Packet`:

`hex,gid,pumx,pumy,pumz,velx,vely,velz,accx,accy,accz,hlc,class_owner,sub_index,swing_x,swing_z,twist,payload`

`payload` is the 40 payload bytes as 80 lowercase hex characters. `swing_x`, `swing_z` and `twist` are the three wire slots in order (swing X, swing Z, twist about Y), as `SWING_TWIST.md` describes. The two reserved bytes are not a column; they are the last four characters of `hex` and are zero.

`lake exe golden_check [path]` reads the committed file, or the path it is given. For each row it decodes `hex`, compares each decoded field with the text in its column (the decimal text must be equal, so a leading zero or a plus sign is a failure), compares the payload, encodes the decoded packet and compares the result with `hex`. The last step is what catches a nonzero reserved byte. It also requires the header row, 64 rows, and that row `n` holds the `hex` of the generator's packet `n`. The check has its own list of the columns and does not share a formatter with the emitter, so a column written in the wrong order by one of them is a failure.

The control: on a passing file it flips each of the 800 bits of each row's `hex` in turn, 51,200 flips, and each one must be rejected. `lake exe golden_check plant` flips one bit (bit 0 of the first `rot` byte of row 0) before the check and must exit with status 1.

All 18 columns take 64 different values in the 64 rows, so no field is constant. The coverage is narrow: `gid`, `hlc`, `class_owner` and `sub_index` stay under 446, so their upper two bytes are zero in every row, and `vel`, `accel` and `rot` stay within 72 codes of -32767, so no row holds a positive Int16. The generator is not changed here, because a change would change `packet_golden.csv`.

The swing-twist converters have their own check, `lake exe rot_check`, described in `SWING_TWIST.md`.

## The Number CORDIC of the JavaScript rotation kernel

`entity_predict_rot.mjs` runs the two CORDIC loops on Numbers and the rest of the kernel on BigInt. A
Number is an IEEE 754 binary64 value. It holds every integer of magnitude 2^53 or less, and the
loops only add, subtract and divide by 2^i before `Math.trunc`. While every value stays within
2^53, each of those results is exact, so the loops compute the integers that the spec, the BigInt
reference and the C kernel compute. `EntityPacket/PredictRotBound.lean` proves that every value
stays within 2^53 for every input of the predictor:

- `cordicVectoring_within`, and `cordicAtan2_vectoring_within` for the entry `cordicAtan2` makes:
  from an entry within `CORDIC_NUMBER_ENTRY_LIMIT` (2^50), every state of the vectoring loop.
- `cordicRotation_within` and `cordicCosSinFold_within`: every state of the rotation loop, for any
  angle, because the fold to a quarter turn is BigInt.
- `predictRot_atan2_within_guard`: every `atan2` of the predictor starts within the limit, for any
  codes, spacings, lag and output rounding. The quaternions it is called on are products of CORDIC
  outputs, and a product's norm is at most the product of its factors' norms, so each squared norm
  stays under 2^98.

Past the limit the kernel throws a `RangeError` instead of rounding. `test/predict_rot_guard.mjs`
checks the refusal, and that the kernel with its guard removed gives a wrong angle for entries
past 2^53. The domain sweep, `predict_rot_sweep.csv`, is 20000 rows drawn from every int16 code,
spacings and lags from -2 to 66, and smooth histories; CI emits it and does not commit it.

The Number kernel gives the same results on every engine. ECMAScript defines Number arithmetic as
binary64 with round to nearest, ties to even, with no fused multiply-add and no wider intermediate.
The C kernel is integer arithmetic only, so `-ffp-contract=off -msse2 -mfpmath=sse` change nothing
in it; CI keeps them on the C harness so that a float added later is compiled one way, and fails
the build if `float` or `double` appears in `entity_predict.h`.
