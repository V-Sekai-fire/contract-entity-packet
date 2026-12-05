// The emitted JavaScript prop payload codec, against the Lean spec's own bytes.
//
//   node test/prop_payload_golden.mjs build/entity_prop_payload.mjs build/prop_payload_golden.csv
//
// Each row is a whole prop packet as Lean encoded it, with the angular velocity codes and the tick
// in its payload. The module must read those numbers from the packet, and writing them over a
// payload of other bytes must give the same hundred bytes. The reserved bytes must not change what
// it reads. It must also refuse the same bytes as soon as they are not a prop: another class byte,
// one byte short.
//
// SPDX-License-Identifier: MIT

import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

const [modulePath, csvPath] = process.argv.slice(2);
if (!modulePath || !csvPath) {
	console.error("usage: node prop_payload_golden.mjs <entity_prop_payload.mjs> <prop_payload_golden.csv>");
	process.exit(2);
}
const { readPropPayload, writePropPayload, OFF_CLASS_OWNER, PAYLOAD_OFFSET, PAYLOAD_LEN, PROP_OFF } = await import(
	pathToFileURL(resolve(modulePath)).href
);
const CLASS_AVATAR = 1;
const CLASS_COMMAND = 128;

const same = (a, b) =>
	a.angVel.length === 3 && a.angVel.every((code, axis) => code === b.angVel[axis]) && a.tick === b.tick;

// The row's problem, or null when the module agrees with it.
function rowError(hex, fields) {
	const wire = new Uint8Array(Buffer.from(hex, "hex"));
	const read = readPropPayload(wire);
	if (read === null) return "the packet is refused";
	if (!same(read, fields)) return "the packet reads as other numbers";
	if (readPropPayload(wire.subarray(0, wire.length - 1)) !== null) return "the packet one byte short is read";
	const reserved = wire.slice();
	reserved.fill(0xff, PROP_OFF.RESERVED, PAYLOAD_OFFSET + PAYLOAD_LEN);
	const readReserved = readPropPayload(reserved);
	if (readReserved === null || !same(readReserved, fields))
		return "the packet with its reserved bytes set is refused or reads as other numbers";
	const written = wire.slice();
	written.fill(0xff, PAYLOAD_OFFSET, PAYLOAD_OFFSET + PAYLOAD_LEN);
	if (Buffer.compare(writePropPayload(written, fields), wire) !== 0) return "the numbers write other bytes";
	const command = wire.slice();
	command[OFF_CLASS_OWNER + 3] = CLASS_COMMAND;
	if (readPropPayload(command) !== null) return "the packet as a command is read";
	const avatar = wire.slice();
	avatar[OFF_CLASS_OWNER + 3] = CLASS_AVATAR;
	if (readPropPayload(avatar) !== null) return "the packet as an avatar is read";
	return null;
}

const [, ...rows] = readFileSync(csvPath, "utf8").trim().split("\n");
let bad = 0;
rows.forEach((row, index) => {
	const [hex, x, y, z, tick] = row.split(",");
	const fields = { angVel: [Number(x), Number(y), Number(z)], tick: BigInt(tick) };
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
console.log(`prop payload golden (js): ${rows.length} rows, ${bad} mismatches`);
process.exit(bad ? 1 : 0);
