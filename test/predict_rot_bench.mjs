// How long one rotation prediction takes in each kernel. Not a gate: it prints.
//
//   node test/predict_rot_bench.mjs build/predict_rot_golden.csv build/entity_predict_rot.mjs build/entity_predict_rot_bigint.mjs
//
// SPDX-License-Identifier: MIT

import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

const [csvPath, ...kernelPaths] = process.argv.slice(2);
if (!csvPath || kernelPaths.length === 0) {
	console.error("usage: node predict_rot_bench.mjs <predict_rot_golden.csv> <kernel.mjs>...");
	process.exit(2);
}
// The golden rows that predict (spacing and lag above 0), so every timed call runs the whole kernel.
const inputs = readFileSync(csvPath, "utf8").trim().split("\n").slice(1)
	.map((row) => row.split(",").map(Number))
	.filter((v) => v[14] > 0 && v[15] > 0)
	.map((v) => [v.slice(0, 3), v.slice(3, 6), v.slice(6, 9), v.slice(9, 12), v[12], v[13], v[14], v[15]]);

for (const kernelPath of kernelPaths) {
	const { predictRotCodes } = await import(pathToFileURL(resolve(kernelPath)).href);
	for (const input of inputs) predictRotCodes(...input);
	const rounds = 8;
	const started = performance.now();
	for (let round = 0; round < rounds; round++) for (const input of inputs) predictRotCodes(...input);
	const microseconds = ((performance.now() - started) * 1000) / (rounds * inputs.length);
	console.log(`${kernelPath}: ${microseconds.toFixed(1)} us a prediction over ${rounds * inputs.length} predictions`);
}
