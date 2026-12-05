/*
 * The emitted rotation kernel, against the Lean spec's own codes.
 *
 *   cc -std=c11 -Wall -Wextra -Werror -I build test/predict_rot_golden.c -o build/predict_rot_golden
 *   build/predict_rot_golden build/predict_rot_golden.csv
 *
 * Each row of the CSV is four rot samples, their three spacings and a lag that the spec
 * evaluated; the C kernel must return the same three codes.
 *
 * SPDX-License-Identifier: MIT
 */

#include "entity_predict.h"

#include <stdio.h>

int main(int argc, char **argv)
{
	if (argc != 2) {
		fprintf(stderr, "usage: predict_rot_golden <predict_rot_golden.csv>\n");
		return 2;
	}
	FILE *f = fopen(argv[1], "r");
	if (!f) {
		perror(argv[1]);
		return 2;
	}
	char line[512];
	int rows = 0, bad = 0;
	if (!fgets(line, sizeof line, f))
		return 2;
	while (fgets(line, sizeof line, f)) {
		int v[19];
		if (sscanf(line, "%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d", &v[0], &v[1], &v[2], &v[3], &v[4],
			    &v[5], &v[6], &v[7], &v[8], &v[9], &v[10], &v[11], &v[12], &v[13], &v[14], &v[15], &v[16], &v[17], &v[18])
			!= 19) {
			bad++;
			continue;
		}
		rows++;
		int16_t samples[4][3], got[3];
		for (int k = 0; k < 4; k++)
			for (int c = 0; c < 3; c++)
				samples[k][c] = (int16_t)v[3 * k + c];
		xr_predict_rot_codes(samples[0], samples[1], samples[2], samples[3], v[12], v[13], v[14], v[15], got);
		if (got[0] != v[16] || got[1] != v[17] || got[2] != v[18]) {
			if (bad < 5)
				printf("row %d: got %d,%d,%d, spec %d,%d,%d (spacings %d,%d,%d, lag %d)\n", rows, got[0], got[1], got[2],
					v[16], v[17], v[18], v[12], v[13], v[14], v[15]);
			bad++;
		}
	}
	fclose(f);
	printf("predict rot golden: %d rows, %d mismatches\n", rows, bad);
	return bad ? 1 : 0;
}
