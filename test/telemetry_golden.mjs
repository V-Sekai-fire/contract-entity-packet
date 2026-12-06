// The emitted JavaScript telemetry codec, against the Lean spec's own bytes.
//
//   node test/telemetry_golden.mjs build/entity_telemetry.mjs build/telemetry_golden.csv \
//       build/telemetry_registry.csv build/telemetry_derive_golden.csv build/heartbeat_golden.csv
//
// The same claims as test/telemetry_golden.c. The message hash goes through the string entry point,
// so a hash over UTF-16 code units instead of UTF-8 bytes fails on the multi-byte messages.
//
// SPDX-License-Identifier: MIT

import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

const [modulePath, goldenPath, registryPath, derivePath, heartbeatPath] = process.argv.slice(2);
if (!heartbeatPath) {
	console.error("usage: node telemetry_golden.mjs <entity_telemetry.mjs> <telemetry_golden.csv> <telemetry_registry.csv> <telemetry_derive_golden.csv> <heartbeat_golden.csv>");
	process.exit(2);
}
const telemetry = await import(pathToFileURL(resolve(modulePath)).href);
const { encodeTelemetry, decodeTelemetry, telemetryMessageHash, sessionLengthBucket, TELEMETRY_REGISTRY, TELEMETRY_KIND,
	TELEMETRY_OFF, OFF_SUB_INDEX } = telemetry;

const rowsOf = (path) => readFileSync(path, "utf8").trim().split("\n").slice(1);
const hexOf = (bytes) => Buffer.from(bytes).toString("hex");
const bytesOf = (hex) => new Uint8Array(Buffer.from(hex, "hex"));
const pairs = (list) => list.map((pair) => `${pair.id}:${pair.value}`).join(";");

function textOf(record) {
	const common = `session=${record.session} build=${record.build}`;
	switch (record.kind) {
		case TELEMETRY_KIND.GAUGE: return `gauge ${common} minute=${record.minuteIndex} metrics=${pairs(record.metrics)}`;
		case TELEMETRY_KIND.SPAN:
			return `span ${common} name=${record.name} start=${record.startOffsetSeconds} duration=${record.durationSeconds} status=${record.status} attributes=${pairs(record.attributes)}`;
		case TELEMETRY_KIND.LOG:
			return `log ${common} severity=${record.severity} event=${record.eventName} file=${record.codeFile} line=${record.line} column=${record.column} hash=${record.messageHash} occurrences=${record.occurrences}`;
		default: return `kind ${record.kind}`;
	}
}

const tryEncode = (record) => { try { return encodeTelemetry(record); } catch { return null; } };
const sameBytes = (a, b) => a !== null && a.length === b.length && a.every((byte, index) => byte === b[index]);

// The row's problem, or null when the module agrees with it.
function rowError(hex, recordText, messageHex) {
	const wire = bytesOf(hex);
	const decoded = decodeTelemetry(wire);
	if (decoded === null) return "the hex is refused";
	if (textOf(decoded) !== recordText) return "the hex decodes to another record";
	if (hexOf(encodeTelemetry(decoded)) !== hex) return "the record encodes to other bytes";
	if (messageHex && telemetryMessageHash(Buffer.from(messageHex, "hex").toString("utf8")) !== decoded.messageHash)
		return "the message hashes to another value";
	if (decodeTelemetry(wire.subarray(0, wire.length - 1)) !== null) return "the hex truncated is read";
	const long = new Uint8Array(wire.length + 1);
	long.set(wire);
	if (decodeTelemetry(long) !== null) return "the hex one byte long is read";
	for (const kind of [0, 4, 255]) {
		const changed = wire.slice();
		changed[TELEMETRY_OFF.KIND] = kind;
		if (decodeTelemetry(changed) !== null) return "the hex under an unknown kind is read";
	}
	const heartbeatSubIndex = wire.slice();
	new DataView(heartbeatSubIndex.buffer).setUint32(OFF_SUB_INDEX, 0x00240001, true);
	if (decodeTelemetry(heartbeatSubIndex) !== null) return "the hex under the heartbeat's subIndex is read";
	for (const index of [0, 3, 40, 47, 98, 99]) {
		const changed = wire.slice();
		changed[index] = 1;
		if (decodeTelemetry(changed) !== null) return "the hex with a nonzero padding byte is read";
	}
	for (let index = 0; index < wire.length; index++) {
		for (const delta of [1, 0x80, 0xff]) {
			const changed = wire.slice();
			changed[index] ^= delta;
			const read = decodeTelemetry(changed);
			if (read !== null && !sameBytes(tryEncode(read), changed))
				return "a changed byte rides along in a record that encodes to other bytes";
		}
	}
	return null;
}

const problems = [];
const golden = rowsOf(goldenPath);
golden.forEach((row, index) => {
	const [hex, recordText, messageHex] = row.split(",");
	const error = rowError(hex, recordText, messageHex);
	if (error) problems.push(`row ${index + 1}: ${error}`);
});

const registryRows = rowsOf(registryPath);
if (registryRows.length !== TELEMETRY_REGISTRY.length) problems.push("the registry has another number of entries");
registryRows.forEach((row, index) => {
	const entry = TELEMETRY_REGISTRY[index];
	const emitted = entry && [entry.id, entry.kind, entry.name, entry.unit, entry.valueType, entry.values.join("|")].join(",");
	if (emitted !== row) problems.push(`registry row ${index + 1}: the module's entry differs`);
});

rowsOf(derivePath).forEach((row, index) => {
	const [name, input, output] = row.split(",");
	const got = name === "message_hash" ? telemetryMessageHash(Buffer.from(input, "hex").toString("utf8")) : sessionLengthBucket(Number(input));
	if (got !== Number(output)) problems.push(`derive row ${index + 1}: ${name} gives ${got}, not ${output}`);
});

rowsOf(heartbeatPath).forEach((row, index) => {
	if (decodeTelemetry(bytesOf(row.split(",")[0])) !== null) problems.push(`heartbeat row ${index + 1} is read as telemetry`);
});

// Saturation: a number past its field's largest value encodes as the largest, never wrapped.
const over = { kind: TELEMETRY_KIND.GAUGE, session: 1n, build: 2 ** 40, minuteIndex: 70000, metrics: [{ id: 1, value: 2 ** 40 }] };
const most = { kind: TELEMETRY_KIND.GAUGE, session: 1n, build: 0xffffffff, minuteIndex: 0xffff, metrics: [{ id: 1, value: 0xffffffff }] };
if (hexOf(encodeTelemetry(over)) !== hexOf(encodeTelemetry(most))) problems.push("an over-range number wraps instead of saturating");
if (tryEncode({ ...most, metrics: [{ id: 7, value: 1 }] }) !== null) problems.push("a span id is encoded as a gauge metric");

// A run that read no rows passes every comparison it made.
if (golden.length === 0) {
	console.log(`${goldenPath} held no rows`);
	process.exit(2);
}
problems.slice(0, 5).forEach((problem) => console.log(problem));
console.log(`telemetry golden (js): ${golden.length} rows, ${problems.length} problems`);
process.exit(problems.length ? 1 : 0);
