import EntityPacket.PredictRotBound
namespace EntityPacket

/-! The rotation kernel as C and as JavaScript. `PredictRot.lean` is the only place the arithmetic
    is written; these are transcriptions. The CORDIC table, the inverse gain and the Number entry
    limit are printed from the values the spec computes, never typed in. The JavaScript kernel runs
    its CORDIC loops on Numbers; the all-BigInt kernel is emitted beside it as its reference.
    `test/predict_rot_golden.c` and `test/predict_rot_golden.mjs` against `predict_rot_golden.csv`
    make each a claim about codes. -/

def cordicAngleLiterals (suffix : String) : String :=
  ", ".intercalate (CORDIC_ANGLES.toList.map (fun angle => s!"{angle}{suffix}"))

def fillRotConstants (template : String) (suffix : String) : String :=
  (template.replace "@CORDIC_ANGLES@" (cordicAngleLiterals suffix)).replace "@CORDIC_GAIN_INVERSE@"
    s!"{CORDIC_GAIN_INVERSE}{suffix}"

/-- The rotation part of `entity_predict.h`. It uses `xr_i128`, `xr_tang` and `xr_rdiv` from the
    position kernel above it. -/
def predictRotCTemplate : String := r#"
/* Rotation: Godot's spherical makima on the rot codes, in whole numbers. Generated from
 * EntityPacket/PredictRot.lean, whose comments are the specification. A quaternion component is
 * fixed point with 40 fraction bits; an angle is binary, 2^42 per turn; logs are half-angle
 * vectors. Every division truncates, except xr_rdiv where the spec rounds. */

__extension__ typedef unsigned __int128 xr_u128;

#define XR_ROT_ONE ((xr_i128)1 << 40)
#define XR_ROT_TURN ((xr_i128)1 << 42)
#define XR_ROT_HALF_TURN ((xr_i128)1 << 41)
#define XR_ROT_QUARTER_TURN ((xr_i128)1 << 40)
#define XR_ROT_TWIST_HALF_ANGLE_PER_CODE ((xr_i128)1 << 25)
#define XR_ROT_SWING_CODE_MAX 32767
#define XR_ROT_TICKS_MAX 64
#define XR_ROT_LOG_LIMIT ((xr_i128)1 << 56)
#define XR_ROT_CORDIC_STEPS 41
#define XR_ROT_CORDIC_INPUT_BITS 41

/* atan(2^-i) of a turn in 2^42 units, and 1 / gain in Q40, as the spec computes them. */
static const int64_t xr_rot_cordic_angles[XR_ROT_CORDIC_STEPS] = { @CORDIC_ANGLES@ };
static const int64_t xr_rot_cordic_gain_inverse = @CORDIC_GAIN_INVERSE@;

typedef struct {
	xr_i128 x, y, z, w;
} xr_rot_quat;

typedef struct {
	xr_i128 x, y, z;
} xr_rot_log;

/* Division by 2^bits, truncated toward zero, as Int.tdiv. A component product comes back to Q40
 * with bits = 40. */
static inline xr_i128 xr_rot_shift(xr_i128 value, int bits)
{
	return value >= 0 ? value >> bits : -((-value) >> bits);
}

static inline int xr_rot_bit_length(xr_i128 value)
{
	xr_u128 magnitude = value < 0 ? -(xr_u128)value : (xr_u128)value;
	int bits = 0;
	while (magnitude) {
		bits++;
		magnitude >>= 1;
	}
	return bits;
}

/* The floor of the square root, and 0 below 0. Newton's method from above. */
static inline xr_i128 xr_rot_isqrt(xr_i128 n)
{
	if (n < 2)
		return n < 0 ? 0 : n;
	xr_u128 target = (xr_u128)n;
	xr_u128 root = (xr_u128)1 << ((xr_rot_bit_length(n) - 1) / 2 + 1);
	for (;;) {
		xr_u128 next = (root + target / root) / 2;
		if (next >= root)
			return (xr_i128)root;
		root = next;
	}
}

/* The angle of (x, y), in [-half turn, half turn]. Vectoring on |y|, so it is odd in y. */
static inline xr_i128 xr_rot_atan2(xr_i128 y, xr_i128 x)
{
	if (x == 0 && y == 0)
		return 0;
	xr_i128 magnitude_x = x < 0 ? -x : x, magnitude_y = y < 0 ? -y : y;
	int bits = xr_rot_bit_length(magnitude_x > magnitude_y ? magnitude_x : magnitude_y);
	xr_i128 scale = bits < XR_ROT_CORDIC_INPUT_BITS ? (xr_i128)1 << (XR_ROT_CORDIC_INPUT_BITS - bits) : 1;
	xr_i128 vector_x = x * scale, vector_y = magnitude_y * scale, angle = 0;
	if (vector_x < 0) {
		xr_i128 turned = vector_x;
		vector_x = vector_y;
		vector_y = -turned;
		angle = XR_ROT_QUARTER_TURN;
	}
	for (int i = 0; i < XR_ROT_CORDIC_STEPS; i++) {
		xr_i128 step_x = xr_rot_shift(vector_x, i), step_y = xr_rot_shift(vector_y, i);
		if (vector_y < 0) {
			vector_x -= step_y;
			vector_y += step_x;
			angle -= xr_rot_cordic_angles[i];
		} else {
			vector_x += step_y;
			vector_y -= step_x;
			angle += xr_rot_cordic_angles[i];
		}
	}
	return y < 0 ? -angle : angle;
}

/* cos and sin in Q40. Rotation on the angle folded into a quarter turn. */
static inline void xr_rot_cos_sin(xr_i128 angle, xr_i128 *cosine, xr_i128 *sine)
{
	xr_i128 reduced = (angle % XR_ROT_TURN + XR_ROT_TURN) % XR_ROT_TURN;
	xr_i128 signed_angle = reduced > XR_ROT_HALF_TURN ? reduced - XR_ROT_TURN : reduced;
	xr_i128 magnitude = signed_angle < 0 ? -signed_angle : signed_angle;
	xr_i128 vector_x = xr_rot_cordic_gain_inverse, vector_y = 0;
	xr_i128 residual = magnitude > XR_ROT_QUARTER_TURN ? XR_ROT_HALF_TURN - magnitude : magnitude;
	for (int i = 0; i < XR_ROT_CORDIC_STEPS; i++) {
		xr_i128 step_x = xr_rot_shift(vector_x, i), step_y = xr_rot_shift(vector_y, i);
		if (residual >= 0) {
			vector_x -= step_y;
			vector_y += step_x;
			residual -= xr_rot_cordic_angles[i];
		} else {
			vector_x += step_y;
			vector_y -= step_x;
			residual += xr_rot_cordic_angles[i];
		}
	}
	*cosine = magnitude > XR_ROT_QUARTER_TURN ? -vector_x : vector_x;
	*sine = signed_angle < 0 ? -vector_y : vector_y;
}

/* a * b applies b first, as Godot's a * b. */
static inline xr_rot_quat xr_rot_mul(xr_rot_quat a, xr_rot_quat b)
{
	xr_rot_quat q = {
		xr_rot_shift(a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y, 40),
		xr_rot_shift(a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x, 40),
		xr_rot_shift(a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w, 40),
		xr_rot_shift(a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z, 40),
	};
	return q;
}

static inline xr_rot_quat xr_rot_conj(xr_rot_quat q)
{
	xr_rot_quat c = { -q.x, -q.y, -q.z, q.w };
	return c;
}

/* q, or -q when that is nearer the reference. */
static inline xr_rot_quat xr_rot_align(xr_rot_quat reference, xr_rot_quat q)
{
	if (reference.x * q.x + reference.y * q.y + reference.z * q.z + reference.w * q.w < 0) {
		xr_rot_quat n = { -q.x, -q.y, -q.z, -q.w };
		return n;
	}
	return q;
}

/* swing * twist of three rot codes. */
static inline xr_rot_quat xr_rot_quat_of_codes(const int16_t codes[3])
{
	xr_i128 swing_x = codes[0], swing_z = codes[1], twist_cos, twist_sin;
	xr_rot_cos_sin((xr_i128)codes[2] * XR_ROT_TWIST_HALF_ANGLE_PER_CODE, &twist_cos, &twist_sin);
	xr_i128 length_squared = swing_x * swing_x + swing_z * swing_z, x = 0, z = 0, w = XR_ROT_ONE;
	if (length_squared != 0) {
		xr_i128 length = xr_rot_isqrt(length_squared * XR_ROT_ONE * XR_ROT_ONE), swing_cos, swing_sin;
		xr_rot_cos_sin(xr_rdiv(length * XR_ROT_QUARTER_TURN, (xr_i128)XR_ROT_SWING_CODE_MAX * XR_ROT_ONE), &swing_cos, &swing_sin);
		x = swing_sin * swing_x * XR_ROT_ONE / length;
		z = swing_sin * swing_z * XR_ROT_ONE / length;
		w = swing_cos;
	}
	xr_rot_quat q = {
		xr_rot_shift(x * twist_cos - z * twist_sin, 40),
		xr_rot_shift(w * twist_sin, 40),
		xr_rot_shift(z * twist_cos + x * twist_sin, 40),
		xr_rot_shift(w * twist_cos, 40),
	};
	return q;
}

static inline xr_i128 xr_rot_round_code(xr_i128 numerator, xr_i128 denominator)
{
	return xr_rdiv(numerator, denominator);
}

static inline xr_i128 xr_rot_clamp_swing(xr_i128 code)
{
	return code > XR_ROT_SWING_CODE_MAX ? XR_ROT_SWING_CODE_MAX : code < -XR_ROT_SWING_CODE_MAX ? -XR_ROT_SWING_CODE_MAX : code;
}

/* The rot codes of a rotation: the twist from y and w, then the swing that is left, with w > 0. */
static inline void xr_rot_codes_of_quat(xr_rot_quat q, int16_t out[3])
{
	xr_i128 twist = xr_rot_round_code(xr_rot_atan2(q.y, q.w), XR_ROT_TWIST_HALF_ANGLE_PER_CODE);
	twist = ((twist + 32768) % 65536 + 65536) % 65536 - 32768;
	xr_i128 swing_w = xr_rot_isqrt(q.y * q.y + q.w * q.w);
	xr_i128 swing_xz = xr_rot_isqrt(q.x * q.x + q.z * q.z);
	out[2] = (int16_t)twist;
	if (swing_xz == 0) {
		out[0] = 0;
		out[1] = 0;
		return;
	}
	xr_i128 half_swing = xr_rot_atan2(swing_xz, swing_w), axis_x, axis_z;
	if (swing_w == 0) {
		int flip = q.x < 0 || (q.x == 0 && q.z < 0);
		axis_x = flip ? -q.x : q.x;
		axis_z = flip ? -q.z : q.z;
	} else {
		axis_x = (q.x * q.w + q.z * q.y) / swing_w;
		axis_z = (q.z * q.w - q.x * q.y) / swing_w;
	}
	xr_i128 denominator = XR_ROT_QUARTER_TURN * swing_xz;
	out[0] = (int16_t)xr_rot_clamp_swing(xr_rot_round_code(half_swing * XR_ROT_SWING_CODE_MAX * axis_x, denominator));
	out[1] = (int16_t)xr_rot_clamp_swing(xr_rot_round_code(half_swing * XR_ROT_SWING_CODE_MAX * axis_z, denominator));
}

static inline xr_i128 xr_rot_vector_length(xr_i128 x, xr_i128 y, xr_i128 z)
{
	return xr_rot_isqrt(x * x + y * y + z * z);
}

/* The half-angle log: axis * atan2(|v|, w). */
static inline xr_rot_log xr_rot_log_half(xr_rot_quat q)
{
	xr_rot_log l = { 0, 0, 0 };
	xr_i128 length = xr_rot_vector_length(q.x, q.y, q.z);
	if (length == 0)
		return l;
	xr_i128 half = xr_rot_atan2(length, q.w);
	l.x = q.x * half / length;
	l.y = q.y * half / length;
	l.z = q.z * half / length;
	return l;
}

/* Godot's get_nearest_log in half angles: the log shifted by whole turns to the one nearest the
 * neighbor. A quaternion with no axis takes the neighbor's. */
static inline xr_rot_log xr_rot_nearest_log_half(xr_rot_quat q, xr_rot_log neighbor)
{
	xr_rot_log l = { 0, 0, 0 }, axis = { q.x, q.y, q.z };
	xr_i128 length = xr_rot_vector_length(q.x, q.y, q.z);
	xr_i128 half = xr_rot_atan2(length, q.w), axis_length = length;
	if (length == 0) {
		axis = neighbor;
		axis_length = xr_rot_vector_length(neighbor.x, neighbor.y, neighbor.z);
	}
	if (axis_length == 0)
		return l;
	xr_i128 projection = (neighbor.x * axis.x + neighbor.y * axis.y + neighbor.z * axis.z) / axis_length;
	xr_i128 magnitude = half + xr_rdiv(projection - half, XR_ROT_TURN) * XR_ROT_TURN;
	l.x = axis.x * magnitude / axis_length;
	l.y = axis.y * magnitude / axis_length;
	l.z = axis.z * magnitude / axis_length;
	return l;
}

static inline xr_i128 xr_rot_clamp_log(xr_i128 value)
{
	return value > XR_ROT_LOG_LIMIT ? XR_ROT_LOG_LIMIT : value < -XR_ROT_LOG_LIMIT ? -XR_ROT_LOG_LIMIT : value;
}

/* The inverse of the half-angle log: (axis * sin |l|, cos |l|). */
static inline xr_rot_quat xr_rot_exp_half(xr_rot_log l)
{
	xr_i128 x = xr_rot_clamp_log(l.x), y = xr_rot_clamp_log(l.y), z = xr_rot_clamp_log(l.z);
	xr_i128 length = xr_rot_vector_length(x, y, z), cosine, sine;
	xr_rot_quat q = { 0, 0, 0, XR_ROT_ONE };
	if (length == 0)
		return q;
	xr_rot_cos_sin(length, &cosine, &sine);
	q.x = x * sine / length;
	q.y = y * sine / length;
	q.z = z * sine / length;
	q.w = cosine;
	return q;
}

/* One axis of the makima value `ahead` ticks after `to`. Godot's Hermite at weight
 * (spacing + ahead) / spacing, multiplied through by spacing^3. */
static inline xr_i128 xr_rot_makima_axis(xr_i128 spacing, xr_i128 gap_pre, xr_i128 gap_pre_pre, xr_i128 ahead,
	xr_i128 pre_pre, xr_i128 pre, xr_i128 from, xr_i128 to)
{
	xr_i128 slope_from = (to - from) / spacing;
	xr_i128 slope_pre = gap_pre == 0 ? slope_from : (from - pre) / gap_pre;
	xr_i128 slope_post = 2 * slope_from - slope_pre;
	xr_i128 slope_pre_pre = gap_pre_pre == 0 ? 2 * slope_pre - slope_from : (pre - pre_pre) / gap_pre_pre;
	xr_i128 slope_post_post = 2 * slope_post - slope_from;
	xr_i128 tangent_from = xr_tang(slope_pre_pre, slope_pre, slope_from, slope_post);
	xr_i128 tangent_to = xr_tang(slope_pre, slope_from, slope_post, slope_post_post);
	xr_i128 d = spacing, u = spacing + ahead;
	return xr_rdiv(d * d * d * from + (-2 * u * u * u + 3 * u * u * d) * (to - from)
			+ (u * u * u - 2 * u * u * d + u * d * d) * d * tangent_from + (u * u * u - u * u * d) * d * tangent_to,
		d * d * d);
}

static inline xr_i128 xr_rot_clamp_ticks(int32_t ticks)
{
	return ticks < 0 ? 0 : ticks > XR_ROT_TICKS_MAX ? XR_ROT_TICKS_MAX : ticks;
}

/* The rot codes predicted lag ticks after s0, from the newest four samples s0 (newest) to s3
 * and their spacings d1 = t0 - t1, d2 = t1 - t2, d3 = t2 - t3. A spacing of 0 is a sample that
 * does not exist yet. Spacings and the lag are clamped to [0, 64]; with no lag, or s0 alone,
 * the prediction is s0. Codes are [swing_x, swing_z, twist]. */
static inline void xr_predict_rot_codes(const int16_t s3[3], const int16_t s2[3], const int16_t s1[3], const int16_t s0[3],
	int32_t d3, int32_t d2, int32_t d1, int32_t lag, int16_t out[3])
{
	xr_i128 spacing = xr_rot_clamp_ticks(d1), ahead = xr_rot_clamp_ticks(lag);
	if (spacing == 0 || ahead == 0) {
		out[0] = s0[0];
		out[1] = s0[1];
		out[2] = s0[2];
		return;
	}
	xr_rot_quat quat_from = xr_rot_quat_of_codes(s1);
	xr_rot_quat quat_pre = xr_rot_align(quat_from, xr_rot_quat_of_codes(s2));
	xr_rot_quat quat_pre_pre = xr_rot_align(quat_pre, xr_rot_quat_of_codes(s3));
	xr_rot_quat quat_to = xr_rot_align(quat_from, xr_rot_quat_of_codes(s0));
	xr_rot_log step = xr_rot_log_half(xr_rot_mul(xr_rot_conj(quat_from), quat_to));
	step.x = step.x * (spacing + ahead) / spacing;
	step.y = step.y * (spacing + ahead) / spacing;
	step.z = step.z * (spacing + ahead) / spacing;
	xr_rot_quat blend = xr_rot_mul(quat_from, xr_rot_exp_half(step));
	xr_rot_quat inverse = xr_rot_conj(blend);
	xr_rot_log log_from = xr_rot_log_half(xr_rot_mul(inverse, quat_from));
	xr_rot_log log_to = xr_rot_log_half(xr_rot_mul(inverse, quat_to));
	xr_rot_log log_pre = xr_rot_log_half(xr_rot_mul(inverse, quat_pre));
	xr_rot_log log_pre_pre = xr_rot_nearest_log_half(xr_rot_mul(inverse, quat_pre_pre), log_pre);
	xr_i128 gap_pre = xr_rot_clamp_ticks(d2), gap_pre_pre = xr_rot_clamp_ticks(d3);
	xr_rot_log value = {
		xr_rot_makima_axis(spacing, gap_pre, gap_pre_pre, ahead, log_pre_pre.x, log_pre.x, log_from.x, log_to.x),
		xr_rot_makima_axis(spacing, gap_pre, gap_pre_pre, ahead, log_pre_pre.y, log_pre.y, log_from.y, log_to.y),
		xr_rot_makima_axis(spacing, gap_pre, gap_pre_pre, ahead, log_pre_pre.z, log_pre.z, log_from.z, log_to.z),
	};
	xr_rot_codes_of_quat(xr_rot_mul(blend, xr_rot_exp_half(value)), out);
}
"#

def predictRotC : String := fillRotConstants predictRotCTemplate ""

/-- The JavaScript kernel up to its CORDIC functions. `@ARITHMETIC@` says which kernel it is. -/
def predictRotJsHead : String := r#"// Generated by EntityPacket/EmitPredictRot.lean from EntityPacket/PredictRot.lean. Do not edit.
//
// Rotation prediction: Godot's spherical makima on the rot codes, in whole numbers.
// @ARITHMETIC@
// PredictRot.lean's comments are the specification. A quaternion component is fixed point with
// 40 fraction bits; an angle is binary, 2^42 per turn; logs are half-angle vectors. BigInt `/`
// truncates toward zero, as Int.tdiv and C `/` do; rdiv rounds half away from zero.
//
// SPDX-License-Identifier: MIT

const ONE = 1n << 40n;
const TURN = 1n << 42n;
const HALF_TURN = 1n << 41n;
const QUARTER_TURN = 1n << 40n;
const TWIST_HALF_ANGLE_PER_CODE = 1n << 25n;
const SWING_CODE_MAX = 32767n;
const TICKS_MAX = 64n;
const LOG_LIMIT = 1n << 56n;
const CORDIC_STEPS = 41;
const CORDIC_INPUT_BITS = 41;

// atan(2^-i) of a turn in 2^42 units, and 1 / gain in Q40, as the spec computes them.
const CORDIC_ANGLES = [@CORDIC_ANGLES@];
const CORDIC_GAIN_INVERSE = @CORDIC_GAIN_INVERSE@;

const absolute = (value) => (value < 0n ? -value : value);
const rdiv = (n, d) => (n >= 0n ? (2n * n + d) / (2n * d) : -((-2n * n + d) / (2n * d)));
const bitLength = (value) => (value === 0n ? 0 : absolute(value).toString(2).length);

function tang(p0, p1, p2, p3) {
	const w1 = 2n * absolute(p3 - p2) + absolute(p3 + p2);
	const w2 = 2n * absolute(p1 - p0) + absolute(p1 + p0);
	const s = w1 + w2;
	return s === 0n ? (p1 + p2) / 2n : (w1 * p1 + w2 * p2) / s;
}

// The floor of the square root, and 0 below 0. Newton's method from above.
function isqrt(n) {
	if (n < 2n) return n < 0n ? 0n : n;
	let root = 1n << BigInt(Math.floor((bitLength(n) - 1) / 2) + 1);
	for (;;) {
		const next = (root + n / root) / 2n;
		if (next >= root) return root;
		root = next;
	}
}

"#

/-- The CORDIC functions of the all-BigInt reference kernel. -/
def predictRotJsCordicBigInt : String := r#"const shift = (value, bits) => (value >= 0n ? value >> BigInt(bits) : -(-value >> BigInt(bits)));

// The angle of (x, y), in [-half turn, half turn]. Vectoring on |y|, so it is odd in y.
function atan2(y, x) {
	if (x === 0n && y === 0n) return 0n;
	const bits = bitLength(absolute(x) > absolute(y) ? absolute(x) : absolute(y));
	const scale = bits < CORDIC_INPUT_BITS ? 1n << BigInt(CORDIC_INPUT_BITS - bits) : 1n;
	let vectorX = x * scale, vectorY = absolute(y) * scale, angle = 0n;
	if (vectorX < 0n) [vectorX, vectorY, angle] = [vectorY, -vectorX, QUARTER_TURN];
	for (let i = 0; i < CORDIC_STEPS; i++) {
		const stepX = shift(vectorX, i), stepY = shift(vectorY, i);
		if (vectorY < 0n) [vectorX, vectorY, angle] = [vectorX - stepY, vectorY + stepX, angle - CORDIC_ANGLES[i]];
		else [vectorX, vectorY, angle] = [vectorX + stepY, vectorY - stepX, angle + CORDIC_ANGLES[i]];
	}
	return y < 0n ? -angle : angle;
}

// [cos, sin] in Q40. Rotation on the angle folded into a quarter turn.
function cosSin(angle) {
	const reduced = ((angle % TURN) + TURN) % TURN;
	const signed = reduced > HALF_TURN ? reduced - TURN : reduced;
	const magnitude = absolute(signed);
	let vectorX = CORDIC_GAIN_INVERSE, vectorY = 0n;
	let residual = magnitude > QUARTER_TURN ? HALF_TURN - magnitude : magnitude;
	for (let i = 0; i < CORDIC_STEPS; i++) {
		const stepX = shift(vectorX, i), stepY = shift(vectorY, i);
		if (residual >= 0n) [vectorX, vectorY, residual] = [vectorX - stepY, vectorY + stepX, residual - CORDIC_ANGLES[i]];
		else [vectorX, vectorY, residual] = [vectorX + stepY, vectorY - stepX, residual + CORDIC_ANGLES[i]];
	}
	return [magnitude > QUARTER_TURN ? -vectorX : vectorX, signed < 0n ? -vectorY : vectorY];
}

"#

/-- The CORDIC functions of the shipped kernel, on Numbers within the proved bound. -/
def predictRotJsCordicNumber : String := r#"// The CORDIC loops run on Numbers. PredictRotBound.lean proves that from an entry within
// CORDIC_NUMBER_ENTRY_LIMIT every value of either loop stays within 2^53, where a Number holds
// every integer and `+`, `-` and Math.trunc of a division by 2^i are exact. It also proves that
// no input of predictRotCodes reaches the guard; the guard keeps any other caller from rounding.
const CORDIC_NUMBER_ENTRY_LIMIT = @CORDIC_NUMBER_ENTRY_LIMIT@;
const NUMBER_ANGLES = CORDIC_ANGLES.map(Number);
const NUMBER_GAIN_INVERSE = Number(CORDIC_GAIN_INVERSE);
const NUMBER_QUARTER_TURN = Number(QUARTER_TURN);
const POWERS = Array.from({ length: CORDIC_STEPS }, (_, i) => 2 ** i);

// The angle of (x, y), in [-half turn, half turn]. Vectoring on |y|, so it is odd in y.
function atan2(y, x) {
	if (x === 0n && y === 0n) return 0n;
	const bits = bitLength(absolute(x) > absolute(y) ? absolute(x) : absolute(y));
	const scale = bits < CORDIC_INPUT_BITS ? 1n << BigInt(CORDIC_INPUT_BITS - bits) : 1n;
	let entryX = x * scale, entryY = absolute(y) * scale, angle = 0;
	if (entryX < 0n) [entryX, entryY, angle] = [entryY, -entryX, NUMBER_QUARTER_TURN];
	if (absolute(entryX) > CORDIC_NUMBER_ENTRY_LIMIT || absolute(entryY) > CORDIC_NUMBER_ENTRY_LIMIT)
		throw new RangeError(`atan2 entry (${entryX}, ${entryY}) is past the Number CORDIC limit`);
	let vectorX = Number(entryX), vectorY = Number(entryY);
	for (let i = 0; i < CORDIC_STEPS; i++) {
		const stepX = Math.trunc(vectorX / POWERS[i]), stepY = Math.trunc(vectorY / POWERS[i]);
		if (vectorY < 0) { vectorX -= stepY; vectorY += stepX; angle -= NUMBER_ANGLES[i]; }
		else { vectorX += stepY; vectorY -= stepX; angle += NUMBER_ANGLES[i]; }
	}
	return y < 0n ? -BigInt(angle) : BigInt(angle);
}

// [cos, sin] in Q40. Rotation on the angle folded into a quarter turn; the fold is BigInt, so any
// angle folds exactly.
function cosSin(angle) {
	const reduced = ((angle % TURN) + TURN) % TURN;
	const signed = reduced > HALF_TURN ? reduced - TURN : reduced;
	const magnitude = absolute(signed);
	let vectorX = NUMBER_GAIN_INVERSE, vectorY = 0;
	let residual = Number(magnitude > QUARTER_TURN ? HALF_TURN - magnitude : magnitude);
	for (let i = 0; i < CORDIC_STEPS; i++) {
		const stepX = Math.trunc(vectorX / POWERS[i]), stepY = Math.trunc(vectorY / POWERS[i]);
		if (residual >= 0) { vectorX -= stepY; vectorY += stepX; residual -= NUMBER_ANGLES[i]; }
		else { vectorX += stepY; vectorY -= stepX; residual += NUMBER_ANGLES[i]; }
	}
	return [BigInt(magnitude > QUARTER_TURN ? -vectorX : vectorX), BigInt(signed < 0n ? -vectorY : vectorY)];
}

"#

/-- The JavaScript kernel after its CORDIC functions. -/
def predictRotJsTail : String := r#"// a * b applies b first, as Godot's a * b. Quaternions are [x, y, z, w].
const mul = (a, b) => [
	(a[3] * b[0] + a[0] * b[3] + a[1] * b[2] - a[2] * b[1]) / ONE,
	(a[3] * b[1] - a[0] * b[2] + a[1] * b[3] + a[2] * b[0]) / ONE,
	(a[3] * b[2] + a[0] * b[1] - a[1] * b[0] + a[2] * b[3]) / ONE,
	(a[3] * b[3] - a[0] * b[0] - a[1] * b[1] - a[2] * b[2]) / ONE,
];
const conj = (q) => [-q[0], -q[1], -q[2], q[3]];
const align = (reference, q) =>
	(reference[0] * q[0] + reference[1] * q[1] + reference[2] * q[2] + reference[3] * q[3] < 0n ? q.map((c) => -c) : q);
const vectorLength = (v) => isqrt(v[0] * v[0] + v[1] * v[1] + v[2] * v[2]);

// swing * twist of three rot codes.
function quatOfCodes([swingCodeX, swingCodeZ, twistCode]) {
	const swingX = BigInt(swingCodeX), swingZ = BigInt(swingCodeZ);
	const [twistCos, twistSin] = cosSin(BigInt(twistCode) * TWIST_HALF_ANGLE_PER_CODE);
	const lengthSquared = swingX * swingX + swingZ * swingZ;
	let x = 0n, z = 0n, w = ONE;
	if (lengthSquared !== 0n) {
		const length = isqrt(lengthSquared * ONE * ONE);
		const [swingCos, swingSin] = cosSin(rdiv(length * QUARTER_TURN, SWING_CODE_MAX * ONE));
		x = (swingSin * swingX * ONE) / length;
		z = (swingSin * swingZ * ONE) / length;
		w = swingCos;
	}
	return [(x * twistCos - z * twistSin) / ONE, (w * twistSin) / ONE, (z * twistCos + x * twistSin) / ONE, (w * twistCos) / ONE];
}

const clampSwing = (code) => (code > SWING_CODE_MAX ? SWING_CODE_MAX : code < -SWING_CODE_MAX ? -SWING_CODE_MAX : code);

// The rot codes of a rotation: the twist from y and w, then the swing that is left, with w > 0.
function codesOfQuat([x, y, z, w]) {
	const twistRounded = rdiv(atan2(y, w), TWIST_HALF_ANGLE_PER_CODE);
	const twist = Number((((twistRounded + 32768n) % 65536n) + 65536n) % 65536n - 32768n);
	const swingW = isqrt(y * y + w * w), swingXZ = isqrt(x * x + z * z);
	if (swingXZ === 0n) return [0, 0, twist];
	const halfSwing = atan2(swingXZ, swingW);
	let axisX, axisZ;
	if (swingW === 0n) {
		const flip = x < 0n || (x === 0n && z < 0n);
		[axisX, axisZ] = flip ? [-x, -z] : [x, z];
	} else {
		axisX = (x * w + z * y) / swingW;
		axisZ = (z * w - x * y) / swingW;
	}
	const denominator = QUARTER_TURN * swingXZ;
	const code = (axis) => Number(clampSwing(rdiv(halfSwing * SWING_CODE_MAX * axis, denominator)));
	return [code(axisX), code(axisZ), twist];
}

// The half-angle log: axis * atan2(|v|, w).
function logHalf(q) {
	const length = vectorLength(q);
	if (length === 0n) return [0n, 0n, 0n];
	const half = atan2(length, q[3]);
	return [(q[0] * half) / length, (q[1] * half) / length, (q[2] * half) / length];
}

// Godot's get_nearest_log in half angles: the log shifted by whole turns to the one nearest the
// neighbor. A quaternion with no axis takes the neighbor's.
function nearestLogHalf(q, neighbor) {
	const length = vectorLength(q);
	const half = atan2(length, q[3]);
	const [axis, axisLength] = length === 0n ? [neighbor, vectorLength(neighbor)] : [q.slice(0, 3), length];
	if (axisLength === 0n) return [0n, 0n, 0n];
	const projection = (neighbor[0] * axis[0] + neighbor[1] * axis[1] + neighbor[2] * axis[2]) / axisLength;
	const magnitude = half + rdiv(projection - half, TURN) * TURN;
	return axis.map((c) => (c * magnitude) / axisLength);
}

const clampLog = (value) => (value > LOG_LIMIT ? LOG_LIMIT : value < -LOG_LIMIT ? -LOG_LIMIT : value);

// The inverse of the half-angle log: (axis * sin |l|, cos |l|).
function expHalf(l) {
	const clamped = l.map(clampLog);
	const length = vectorLength(clamped);
	if (length === 0n) return [0n, 0n, 0n, ONE];
	const [cosine, sine] = cosSin(length);
	return [(clamped[0] * sine) / length, (clamped[1] * sine) / length, (clamped[2] * sine) / length, cosine];
}

// One axis of the makima value `ahead` ticks after `to`. Godot's Hermite at weight
// (spacing + ahead) / spacing, multiplied through by spacing^3.
function makimaAxis(spacing, gapPre, gapPrePre, ahead, prePre, pre, from, to) {
	const slopeFrom = (to - from) / spacing;
	const slopePre = gapPre === 0n ? slopeFrom : (from - pre) / gapPre;
	const slopePost = 2n * slopeFrom - slopePre;
	const slopePrePre = gapPrePre === 0n ? 2n * slopePre - slopeFrom : (pre - prePre) / gapPrePre;
	const slopePostPost = 2n * slopePost - slopeFrom;
	const tangentFrom = tang(slopePrePre, slopePre, slopeFrom, slopePost);
	const tangentTo = tang(slopePre, slopeFrom, slopePost, slopePostPost);
	const d = spacing, u = spacing + ahead;
	return rdiv(d * d * d * from + (-2n * u * u * u + 3n * u * u * d) * (to - from)
		+ (u * u * u - 2n * u * u * d + u * d * d) * d * tangentFrom + (u * u * u - u * u * d) * d * tangentTo, d * d * d);
}

const clampTicks = (ticks) => {
	const value = BigInt(ticks);
	return value < 0n ? 0n : value > TICKS_MAX ? TICKS_MAX : value;
};

/**
 * The rot codes predicted `lag` ticks after s0, from the newest four samples s0 (newest) to s3 and
 * their spacings d1 = t0 - t1, d2 = t1 - t2, d3 = t2 - t3. A spacing of 0 is a sample that does
 * not exist yet. Spacings and the lag are clamped to [0, 64]; with no lag, or s0 alone, the
 * prediction is s0. Codes are [swing_x, swing_z, twist] numbers; so is the result.
 */
export function predictRotCodes(s3, s2, s1, s0, d3, d2, d1, lag) {
	const spacing = clampTicks(d1), ahead = clampTicks(lag);
	if (spacing === 0n || ahead === 0n) return [...s0];
	const quatFrom = quatOfCodes(s1);
	const quatPre = align(quatFrom, quatOfCodes(s2));
	const quatPrePre = align(quatPre, quatOfCodes(s3));
	const quatTo = align(quatFrom, quatOfCodes(s0));
	const step = logHalf(mul(conj(quatFrom), quatTo));
	const blend = mul(quatFrom, expHalf(step.map((c) => (c * (spacing + ahead)) / spacing)));
	const inverse = conj(blend);
	const logFrom = logHalf(mul(inverse, quatFrom));
	const logTo = logHalf(mul(inverse, quatTo));
	const logPre = logHalf(mul(inverse, quatPre));
	const logPrePre = nearestLogHalf(mul(inverse, quatPrePre), logPre);
	const gapPre = clampTicks(d2), gapPrePre = clampTicks(d3);
	const value = [0, 1, 2].map((axis) => makimaAxis(spacing, gapPre, gapPrePre, ahead, logPrePre[axis], logPre[axis], logFrom[axis], logTo[axis]));
	return codesOfQuat(mul(blend, expHalf(value)));
}
"#

def predictRotJsWith (arithmetic cordic : String) : String :=
  fillRotConstants (predictRotJsHead.replace "@ARITHMETIC@" arithmetic ++ cordic ++ predictRotJsTail) "n"

/-- The shipped kernel: BigInt, with its CORDIC loops on Numbers. -/
def predictRotJs : String :=
  predictRotJsWith "BigInt, but for the two CORDIC loops: they run on Numbers, exact by PredictRotBound.lean."
    (predictRotJsCordicNumber.replace "@CORDIC_NUMBER_ENTRY_LIMIT@" s!"{CORDIC_NUMBER_ENTRY_LIMIT}n")

/-- The reference: the same kernel all in BigInt. -/
def predictRotJsBigInt : String :=
  predictRotJsWith "All BigInt: the reference that entity_predict_rot.mjs, whose CORDIC runs on Numbers, must equal."
    predictRotJsCordicBigInt

/-- Rows of four samples, three spacings, a lag and the codes the spec predicts from them. -/
def predictRotRows (cases : Array RotPredictCase) : String := Id.run do
  let mut out := "s3x,s3z,s3t,s2x,s2z,s2t,s1x,s1z,s1t,s0x,s0z,s0t,d3,d2,d1,lag,px,pz,pt\n"
  for c in cases do
    let p := predictRotCodes c.s3 c.s2 c.s1 c.s0 c.d3 c.d2 c.d1 c.lag
    out := out ++ s!"{c.s3.1},{c.s3.2.1},{c.s3.2.2},{c.s2.1},{c.s2.2.1},{c.s2.2.2},{c.s1.1},{c.s1.2.1},{c.s1.2.2},"
      ++ s!"{c.s0.1},{c.s0.2.1},{c.s0.2.2},{c.d3},{c.d2},{c.d1},{c.lag},{p.1},{p.2.1},{p.2.2}\n"
  return out

def predictRotGolden : String := predictRotRows (rotPredictCases 512)

/-- Not committed: CI emits it to hold the kernels to the spec past the golden rows. -/
def PREDICT_ROT_SWEEP_ROWS : Nat := 20000

def predictRotSweep : String := predictRotRows (rotPredictSweepCases PREDICT_ROT_SWEEP_ROWS)

end EntityPacket
