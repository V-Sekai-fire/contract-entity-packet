// The emitted JavaScript rotation kernel, against the Lean spec's own codes.
//
//   node test/predict_rot_golden.mjs build/entity_predict_rot.mjs build/predict_rot_golden.csv
//
// SPDX-License-Identifier: MIT

import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

const [modulePath, csvPath] = process.argv.slice(2);
if (!modulePath || !csvPath) {
	console.error("usage: node predict_rot_golden.mjs <entity_predict_rot.mjs> <predict_rot_golden.csv>");
	process.exit(2);
}
const { predictRotCodes } = await import(pathToFileURL(resolve(modulePath)).href);
const [, ...rows] = readFileSync(csvPath, "utf8").trim().split("\n");
let bad = 0;
rows.forEach((row, index) => {
	const v = row.split(",").map(Number);
	const samples = [0, 1, 2, 3].map((k) => v.slice(3 * k, 3 * k + 3));
	const got = predictRotCodes(...samples, v[12], v[13], v[14], v[15]);
	if (got.join(",") !== v.slice(16).join(",")) {
		if (bad < 5) console.log(`row ${index + 1}: got ${got.join(",")}, spec ${v.slice(16).join(",")} (spacings ${v.slice(12, 15).join(",")}, lag ${v[15]})`);
		bad++;
	}
});
console.log(`predict rot golden (js): ${rows.length} rows, ${bad} mismatches`);
process.exit(bad ? 1 : 0);
