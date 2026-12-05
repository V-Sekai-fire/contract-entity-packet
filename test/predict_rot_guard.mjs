// The Number CORDIC of the JavaScript rotation kernel is exact only within the bound that
// PredictRotBound.lean proves. Past it, the kernel must refuse rather than round.
//
//   node test/predict_rot_guard.mjs build/entity_predict_rot.mjs build/entity_predict_rot_bigint.mjs
//
// The kernels export only predictRotCodes, and no input of it reaches the guard: that is the
// theorem. So this test imports each kernel's CORDIC functions from its source text.
//
// SPDX-License-Identifier: MIT

import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const [numberPath, bigIntPath] = process.argv.slice(2);
if (!numberPath || !bigIntPath) {
	console.error("usage: node predict_rot_guard.mjs <entity_predict_rot.mjs> <entity_predict_rot_bigint.mjs>");
	process.exit(2);
}

const GUARD = "\tif (absolute(entryX) > CORDIC_NUMBER_ENTRY_LIMIT || absolute(entryY) > CORDIC_NUMBER_ENTRY_LIMIT)\n";
const LIMIT = 1n << 50n;
const PAST_EXACT = 1n << 60n;

const cordicOf = (source) => import(`data:text/javascript,${encodeURIComponent(`${source}\nexport { atan2, cosSin };\n`)}`);
const numberSource = readFileSync(numberPath, "utf8");
const number = await cordicOf(numberSource);
const bigInt = await cordicOf(readFileSync(bigIntPath, "utf8"));

let failures = 0;
async function check(name, body) {
	try {
		await body();
		console.log(`ok: ${name}`);
	} catch (error) {
		failures++;
		console.log(`FAIL: ${name}\n      ${error.message.split("\n")[0]}`);
	}
}

await check("an atan2 entry past 2^53 is refused, not rounded", () => {
	assert.throws(() => number.atan2(PAST_EXACT, 3n), RangeError);
	assert.throws(() => number.atan2(-5n, -PAST_EXACT), RangeError);
});

await check("an atan2 entry one past the limit is refused, and one at it is the exact angle", () => {
	assert.throws(() => number.atan2(LIMIT + 1n, 7n), RangeError);
	for (const [y, x] of [[LIMIT, 7n], [LIMIT, LIMIT], [-LIMIT, -LIMIT + 1n], [3n, -LIMIT]]) {
		assert.equal(number.atan2(y, x), bigInt.atan2(y, x), `atan2(${y}, ${x})`);
	}
});

await check("the BigInt reference takes the same entry, so the refusal is the guard's", () => {
	assert.equal(typeof bigInt.atan2(PAST_EXACT, 3n), "bigint");
});

await check("planted: without its guard, the Number kernel rounds past 2^53 and gives a wrong angle", async () => {
	assert.ok(numberSource.includes(GUARD), "the kernel has no entry guard");
	const unguarded = await cordicOf(numberSource.replace(GUARD, "\tif (false)\n"));
	// The angle follows only the turn directions, so rounding shows where it flips one: about one
	// entry in 40000 past 2^53. These four flip one, and the unguarded angle is off by 2.
	const entries = [
		[47014066031424001n, 20931083121095358n],
		[45392991436908663n, -34689723487813122n],
		[-12203390335909390n, 22927384056118674n],
		[158153314579893998n, -36182883350800142n],
	];
	const rounded = entries.filter(([y, x]) => unguarded.atan2(y, x) !== bigInt.atan2(y, x));
	assert.ok(rounded.length > 0, "the unguarded kernel gave the BigInt angle for every entry past 2^53");
});

await check("cos and sin of an angle past 2^53 are exact: the fold to a quarter turn is BigInt", () => {
	for (const angle of [PAST_EXACT + 12345n, -(PAST_EXACT * 5n) - 77n, (1n << 70n) + (1n << 39n)]) {
		assert.deepEqual(number.cosSin(angle), bigInt.cosSin(angle), `cosSin(${angle})`);
	}
});

console.log(failures ? `predict rot guard: ${failures} FAILED` : "predict rot guard: all checks pass");
process.exit(failures ? 1 : 0);
