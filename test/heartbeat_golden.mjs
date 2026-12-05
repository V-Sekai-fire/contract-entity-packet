// The emitted JavaScript heartbeat codec, against the Lean spec's own bytes.
//
//   node test/heartbeat_golden.mjs build/entity_heartbeat.mjs build/heartbeat_golden.csv
//
// Each row is the hex Lean encoded and the five fields it encoded. The module must encode the
// fields to that hex and decode the hex to those fields, and refuse the same bytes as soon as they
// are not a heartbeat: another class byte, another command type, one byte short.
//
// SPDX-License-Identifier: MIT

import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

const [modulePath, csvPath] = process.argv.slice(2);
if (!modulePath || !csvPath) {
	console.error("usage: node heartbeat_golden.mjs <entity_heartbeat.mjs> <heartbeat_golden.csv>");
	process.exit(2);
}
const { encodeIslandHeartbeat, decodeIslandHeartbeat, OFF_CLASS_OWNER, OFF_SUB_INDEX, COMMAND_ISLAND_HEARTBEAT } =
	await import(pathToFileURL(resolve(modulePath)).href);
const CLASS_PROP = 4;

const hexOf = (bytes) => Buffer.from(bytes).toString("hex");
const same = (a, b) =>
	a.zone === b.zone && a.owner === b.owner && a.epoch === b.epoch && a.tick === b.tick && a.durableTick === b.durableTick;

// The row's problem, or null when the module agrees with it.
function rowError(hex, fields) {
	if (hexOf(encodeIslandHeartbeat(fields)) !== hex) return "the fields encode to other bytes";
	const wire = new Uint8Array(Buffer.from(hex, "hex"));
	const decoded = decodeIslandHeartbeat(wire);
	if (decoded === null) return "the hex is refused";
	if (!same(decoded, fields)) return "the hex decodes to other fields";
	if (decodeIslandHeartbeat(wire.subarray(0, wire.length - 1)) !== null) return "the hex one byte short is read";
	const prop = wire.slice();
	prop[OFF_CLASS_OWNER + 3] = CLASS_PROP;
	if (decodeIslandHeartbeat(prop) !== null) return "the hex as a prop is read";
	const otherType = wire.slice();
	otherType[OFF_SUB_INDEX] = COMMAND_ISLAND_HEARTBEAT + 1;
	if (decodeIslandHeartbeat(otherType) !== null) return "the hex as another command type is read";
	return null;
}

const [, ...rows] = readFileSync(csvPath, "utf8").trim().split("\n");
let bad = 0;
rows.forEach((row, index) => {
	const [hex, zone, owner, epoch, tick, durableTick] = row.split(",");
	const fields = { zone: Number(zone), owner: BigInt(owner), epoch: BigInt(epoch), tick: BigInt(tick), durableTick: BigInt(durableTick) };
	const error = rowError(hex, fields);
	if (error) {
		if (bad < 5) console.log(`row ${index + 1}: ${error}`);
		bad++;
	}
});
// A run that read no rows passes every comparison it made.
if (rows.length === 0) {
	console.log(`${csvPath} held no rows`);
	process.exit(2);
}
console.log(`heartbeat golden (js): ${rows.length} rows, ${bad} mismatches`);
process.exit(bad ? 1 : 0);
