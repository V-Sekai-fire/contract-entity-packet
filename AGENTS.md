# AGENTS.md

Shared rules for every hidama repository: https://github.com/V-Sekai-fire/hidama-fdb/blob/main/AGENTS.md

## This repository

The Lean 4 source of truth for the fixed-size, all-integral entity packet: layout, classes, the island heartbeat, anonymous telemetry, a prop's payload, the prediction kernels and the codecs emitted from them. `README.md` holds the byte layout. The numbers are the contract: never reuse or renumber one, only append.

This repository may include only the Lean spec, its property tests, the emitted C, JavaScript and Python files, the golden vectors, and the differential tests that hold the emitted files to the Lean bytes. It has no floating point in the integer kernels, and no engine code.

### What lives where
- `EntityPacket/`: the spec. `Codec.lean` names each offset once, and the encoder, the decoder and the emitters read it. `Classes.lean` lists the classes once.
- `Emit.lean`, `*Check.lean`, `Main.lean`: the executables. Targets are in `lakefile.toml`: `packet_demo`, `packet_emit`, `rot_check`, `predict_check`, `rot_predict_check`, `golden_check`, `hlc_check`, `heartbeat_check`, `telemetry_check` and `prop_payload_check`.
- `test/`: the C and JavaScript differentials against the Lean bytes, and the planted-fault and bound checks.
- `VERIFY.md`: the differentials that keep the C codec, the Python codec and the engine in agreement with the spec.

### Checks
The ruleset on `main` has a merge queue and requires one check: `prek`. The workflow `lake build` (`.github/workflows/lake-build.yml`) also runs on `merge_group`, pull requests and `main`, and it holds the real gates, so treat it as required too.

`prek` (`.github/workflows/prek.yml`, `j178/prek-action`): the hooks in `.pre-commit-config.yaml`. They report and never rewrite files.

`lake build` runs these commands in order:

    lake build EntityPacket
    lake exe packet_demo
    lake exe packet_emit
    diff -u packet_golden.csv build/packet_golden.csv
    diff -u packet_golden_full.csv build/packet_golden_full.csv
    lake build golden_check && lake exe golden_check
    ! lake exe golden_check plant
    diff -u xr_grid_entity_packet.h build/xr_grid_entity_packet.h
    cc -std=c11 -Wall -Wextra -Werror -I build test/golden.c -o build/golden && ./build/golden build/packet_golden.csv
    lake build heartbeat_check && lake exe heartbeat_check
    ! lake exe heartbeat_check plant
    lake build telemetry_check && lake exe telemetry_check
    ! lake exe telemetry_check plant-<check>   # each of size, class-owner, sub-index, kind, values, padding
    lake build prop_payload_check && lake exe prop_payload_check
    ! lake exe prop_payload_check plant
    ! lake exe prop_payload_check plant-reserved
    lake build rot_check && lake exe rot_check
    lake build predict_check && lake exe predict_check
    ! lake exe predict_check plant
    lake build rot_predict_check && lake exe rot_predict_check
    ! lake exe rot_predict_check plant
    lake env lean test/predict_rot_proved.lean
    ! grep -nwE 'float|double' build/entity_predict.h

Between them, the workflow also diffs every emitted header, module and vector file below against a fresh `lake exe packet_emit`, runs each C and JavaScript codec against its golden CSV with `test/*_golden.c` and `test/*_golden.mjs`, and plants a fault in each codec that the differential must catch. Read the workflow for the full list before you add a gate: a new emitted file needs a diff step and a planted fault.

### Generated files: do not edit by hand
`lake exe packet_emit` writes all of these to `build/`. Copy the new file over the one at the root, and commit both the spec change and the copy in the same PR.

- `packet_golden.csv`, `packet_golden_full.csv`
- `xr_grid_entity_packet.h`, `xr_grid_entity_packet.py` (CI does not diff the Python module, so regenerate it by hand in the same PR)
- `entity_heartbeat.h`, `entity_heartbeat.mjs`, `heartbeat_golden.csv`
- `entity_telemetry.h`, `entity_telemetry.mjs`, `telemetry_golden.csv`, `telemetry_registry.csv`, `telemetry_derive_golden.csv`
- `entity_prop_payload.h`, `entity_prop_payload.mjs`, `prop_payload_golden.csv`
- `entity_predict.h`, `predict_golden.csv`
- `entity_predict_rot.mjs`, `entity_predict_rot_bigint.mjs`, `predict_rot_golden.csv`

Edit the Lean under `EntityPacket/`, never the emitted file.

### Consumers
Other repositories copy these files unchanged: hidama-fdb (`spike/5020-cube-sandbox/net/`, `spike/5013-entity-etnf/fixtures/`) and hidama-netphysd (`tools/predict_golden.csv`). After a change, update each copy from the new commit in its own PR.

### Not yet done
There is no `REUSE.toml` and no `LICENSES/` directory here yet. Add them as the shared rules describe.
