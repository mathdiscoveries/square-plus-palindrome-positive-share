"""Hermetic exact computation script for square-plus-palindrome-positive-share."""

from __future__ import annotations

# Standard Library
from array import array
from fractions import Fraction
import json
from math import isqrt, sqrt
from pathlib import Path

# First Party
from ouropen_emit import Emitter

HERE = Path(__file__).resolve().parent
DATA_DIR = HERE / 'data'

NON_SQ_MOD11 = {2, 6, 7, 8, 10}
SHELL = Fraction(9, 10)
BAND_TARGET = 9_000_000
MODULUS = 110

LEAN_EVEN_BAND_MISSES = [
    0, 0, 29773560, 75892000, 115467500,
    144601450, 167219500, 185443600, 200537050, 213305400,
]
LEAN_ODD_BAND_MISSES = [
    104251522, 72629326, 0, 0, 0, 0, 0, 0, 0, 0,
]


def floor_dec(val: Fraction, digits: int, commas: bool = False) -> str:
    """Format val truncated downward to `digits` decimal places (outward-safe)."""
    scale = 10**digits
    scaled = (val.numerator * scale) // val.denominator
    whole, frac = divmod(scaled, scale)
    whole_s = f'{whole:,}'.replace(',', '{,}') if commas else str(whole)
    return f'{whole_s}.{frac:0{digits}d}'


def gen_palindromes_up_to(limit: int) -> list[int]:
    """For a positive integer limit, return all base-10 palindromes P with 0 <= P < limit."""
    pals = [0]
    max_len = len(str(max(1, limit - 1)))
    for length in range(1, max_len + 1):
        half = (length + 1) // 2
        start = 10**(half - 1)
        end = 10**half
        odd = (length % 2 == 1)
        for prefix in range(start, end):
            s = str(prefix)
            p = int(s + (s[-2::-1] if odd else s[::-1]))
            if p < limit:
                pals.append(p)
    pals.sort()
    return pals


def exact_census_up_to_1e6() -> tuple[dict[int, tuple[int, int, int]], list[int], dict[int, int], int]:
    """Compute exact reachability and representation counts in R for 0 <= n < 10^6 from scratch."""
    limit = 10**6
    pals = gen_palindromes_up_to(limit)
    counts = array('H', [0]) * limit
    squares = [k * k for k in range(isqrt(limit - 1) + 1)]
    for p in pals:
        cap = limit - p
        for sq in squares:
            if sq >= cap:
                break
            counts[sq + p] += 1

    first_e: list[int] = []
    for n in range(1, limit):
        if counts[n] == 0:
            first_e.append(n)
            if len(first_e) == 14:
                break

    shell_stats: dict[int, tuple[int, int, int]] = {}
    for d in range(1, 7):
        lo, hi = 10**(d - 1), 10**d
        slice_counts = counts[lo:hi]
        miss = slice_counts.count(0)
        sr = sum(slice_counts)
        shell_stats[d] = (hi - lo, miss, sr)

    strip_n_misses: dict[int, int] = {}
    for h in (1, 2, 3):
        b = 100**h
        strip_n_misses[h] = sum(
            1 for n in range(b // 2, b) if (n % 11 in NON_SQ_MOD11) and counts[n] == 0
        )

    b3 = 10**6
    odd_pals_h3 = [p for p in pals if 1 <= p < b3 // 10 and (len(str(p)) % 2 == 1)]
    max_span_h3 = 0
    for p in odd_pals_h3:
        lo_k = isqrt(b3 // 2 - p - 1) + 1 if b3 // 2 > p else 0
        hi_k = isqrt(b3 - 1 - p)
        if hi_k >= lo_k:
            max_span_h3 = max(max_span_h3, hi_k - lo_k)

    return shell_stats, first_e, strip_n_misses, max_span_h3


def check_lemma_2_1_small() -> tuple[int, int]:
    """Check all Lemma 14 prefixes and the three Lemma 12 leading sets 1–4, 5–9 and 1–9 for odd lengths 3, 5, 7."""
    max_block_num = 0
    max_prefix_num = 0
    for j in (1, 2, 3):
        for t in range(1, j + 1):
            free = j + 1 - t
            u = 10**free
            for pref in range(10**(t - 1), 10**t):
                sp = str(pref)
                counts = [0] * 11
                for mid in range(u):
                    sm = str(mid).zfill(free)
                    half = sp + sm
                    p = int(half + half[-2::-1])
                    counts[p % 11] += 1
                for c in counts:
                    max_prefix_num = max(max_prefix_num, abs(11 * c - u))
        for a_set in (range(1, 5), range(5, 10), range(1, 10)):
            u = len(a_set) * (10**j)
            counts = [0] * 11
            for d0 in a_set:
                for mid in range(10**j):
                    half = str(d0) + str(mid).zfill(j)
                    p = int(half + half[-2::-1])
                    counts[p % 11] += 1
            for c in counts:
                max_block_num = max(max_block_num, abs(11 * c - u))
    return max_block_num, max_prefix_num


def width_witness(
    scale: int, den: int, lo: int, hi: int, p_lo: int, p_hi: int,
) -> int:
    """Outward-rounded integer witness t - b matching Sec3Cert.validWit."""
    pt = min(max(lo, p_lo), p_hi)
    num_hi = scale * max(0, hi - pt)
    num_lo = scale * max(0, lo - pt)
    top = isqrt((num_hi + den - 1) // den)
    while den * top * top < num_hi:
        top += 1
    bot = isqrt(num_lo // den)
    assert num_hi <= den * top * top and den * bot * bot <= num_lo
    return top - bot


def partition_weights(
    lo: int, hi: int, parity: int,
) -> tuple[list[int], list[int]]:
    """5-family per-digit 10^8-scaled root-width weights matching Lean."""
    ev = [0] * 10
    od = [0] * 10
    for s in range(1, 10):
        if parity == 0:
            ev[s] += width_witness(10**8, 81, lo, hi, 0, 10)
            ev[s] += width_witness(10**8, 1, lo, hi, 10 * s, 10 * (s + 1))
            od[s] += width_witness(10**10, 81, lo, hi, 0, 10)
            for d in range(10):
                p = 10 * s + d
                ev[s] += width_witness(10**8, 1, lo, hi, 100 * p, 100 * (p + 1))
                od[s] += width_witness(10**8, 1, lo, hi, 10 * p, 10 * (p + 1))
        else:
            ev[s] += width_witness(10**9, 81, lo, hi, 0, 10)
            od[s] += width_witness(10**9, 81, lo, hi, 0, 10)
            od[s] += width_witness(10**9, 1, lo, hi, 10 * s, 10 * (s + 1))
            for d in range(10):
                p = 10 * s + d
                ev[s] += width_witness(10**7, 1, lo, hi, 10 * p, 10 * (p + 1))
                od[s] += width_witness(10**9, 1, lo, hi, 100 * p, 100 * (p + 1))
    return ev, od


def partition_shell_bound(parity: int):
    """Exact 10-band x 110-residue Lean certificate."""
    den, band_misses = 99 * 10**8, []
    for band in range(10):
        lo = 1000 + 900 * band
        ev, od = partition_weights(lo, lo + 900, parity)
        miss = 0
        for r in range(MODULUS):
            m11 = sum((k*k - r) % 11 == 0 for k in range(11))
            occ = sum(
                ev[(r - k*k) % 10] * m11 + od[(r - k*k) % 10]
                for k in range(10)
            )
            miss += max(0, BAND_TARGET - occ)
        band_misses.append(miss)
    shares = [Fraction(m, den) for m in band_misses]
    return Fraction(sum(band_misses), den), shares, band_misses


def lean_finite_even_bound(lim_even: Fraction, h: int) -> Fraction:
    """Exact Section3.shell_partition_even(h) lower bound for s(2h)."""
    err_num = 1101 + 2201 * 10**h + 10 * (900 + 99 * h) * (10**h + 110)
    return lim_even - Fraction(err_num, 9 * 10**(2 * h - 1))


def lean_finite_odd_bound(lim_odd: Fraction, h: int) -> Fraction:
    """Exact Section3.shell_partition_odd(h) lower bound for s(2h+1)."""
    err_num = 1101 + 12104 * 10**h + 10 * (999 + 99 * h) * (4 * 10**h + 110)
    return lim_odd - Fraction(err_num, 9 * 10**(2 * h))


def main() -> None:
    e = Emitter()

    shell_small, first_e, strip_n_misses, max_span_h3 = exact_census_up_to_1e6()
    expected_first_e = [35, 46, 61, 62, 63, 74, 76, 79, 94, 95, 96, 98, 116, 118]
    e.check('first_14_exceptions_match', first_e == expected_first_e)
    e.check('strip_misses_h1_h2_h3_match',
            strip_n_misses == {1: 10, 2: 1167, 3: 121296})
    e.check('max_span_h3_is_315', max_span_h3 == 315)

    m1 = json.loads((DATA_DIR / 'moments-D1-10.json').read_text())
    m2 = json.loads((DATA_DIR / 'moments-D11-12.json').read_text())
    moments = {**m1, **m2}
    for d in range(1, 7):
        cnt, miss, sr, _ = moments[str(d)]['all']
        e.check(f'census_match_D{d}', shell_small[d] == (cnt, miss, sr))

    for d in range(1, 13):
        if d <= 6:
            cnt, miss, sr = shell_small[d]
        else:
            cnt, miss, sr, _ = moments[str(d)]['all']
        share = miss / cnt
        e.emit(f'census_miss_D{d}', miss, note=f'Exact exception count in D={d} shell')
        e.emit(f'census_share_D{d}', f'{share:.4f}', note=f'Exception share s({d}) rounded to 4 decimals')
        e.emit(f'census_er_D{d}', f'{sr / cnt:.4f}', note=f'Mean representations E[r] in D={d} shell')

    g_vals = [
        sum(1 for a in range(11) if (a * a + r) % 11 in NON_SQ_MOD11)
        for r in range(11)
    ]
    e.check('lemma1_4_table_exact', g_vals == [0, 6, 5, 6, 6, 6, 5, 5, 5, 6, 5])
    e.check('lemma1_4_sum_55', sum(g_vals) == 55 and max(g_vals) == 6)

    thm1a_h3 = Fraction(3, 55) * 100**3 - Fraction(641, 110) * 10**3 + 1
    e.check('thm1a_h3_exact', thm1a_h3 == Fraction(535911, 11))
    disc = (641 / 110)**2 - 4 * (3 / 5500) * 1
    root_x = ((641 / 110) + sqrt(disc)) / (2 * (3 / 5500))
    smooth_zero = root_x * root_x
    e.check('thm1b_smooth_zero_range', 114129944.0 < smooth_zero < 114129945.0)

    e.emit('strip_miss_h1', strip_n_misses[1], note='Exact upper-strip N-class exceptions at h=1')
    e.emit('strip_miss_h2', strip_n_misses[2], note='Exact upper-strip N-class exceptions at h=2')
    e.emit('strip_miss_h3', strip_n_misses[3], note='Exact upper-strip N-class exceptions at h=3')
    e.emit('max_span_h3', max_span_h3, note='Observed maximum root span in upper strip at h=3')
    e.emit('thm1a_h3_num', thm1a_h3.numerator, note='Exact numerator of Theorem 7 bound at h=3 (over 11)')
    e.emit('thm1a_h3_dec', floor_dec(thm1a_h3, 1, commas=True),
           note='Outward-safe truncated decimal lower bound for Theorem 7 at h=3')
    e.emit('thm1b_smooth_zero', f'{smooth_zero:,.1f}'.replace(',', '{,}'),
           note='Positive root of Theorem 9 smooth lower bound')
    e.emit('thm1c_dec', floor_dec(Fraction(3, 5500), 7),
           note='Outward-safe truncated decimal lower bound for 3/5500')
    e.emit('thm1d_dec', floor_dec(Fraction(2, 33), 6),
           note='Outward-safe truncated decimal lower bound for 2/33')

    max_block_num, max_prefix_num = check_lemma_2_1_small()
    e.check('lemma2_1_small_exact', max_block_num <= 11 and max_prefix_num == 10)
    e.emit('lemma2_1_checked_max_prefix', max_prefix_num,
           note='Max |11 c_r - |Pi|| over fixed-prefix odd palindromes of lengths 3, 5, 7')

    a_val, z_val = Fraction(752, 1000), Fraction(949, 1000)
    main_2a = Fraction(9, 22) - Fraction(5, 22) * (a_val + z_val)
    e.check('thm2a_main_exact', main_2a == Fraction(9, 400))
    e.check('thm2a_share_exact', main_2a / SHELL == Fraction(1, 40))

    even_lim, even_bands, even_misses = partition_shell_bound(0)
    odd_lim, odd_bands, odd_misses = partition_shell_bound(1)
    e.check('lean_even_band_misses_exact', even_misses == LEAN_EVEN_BAND_MISSES)
    e.check('lean_odd_band_misses_exact', odd_misses == LEAN_ODD_BAND_MISSES)
    e.check('thm2b_even_liminf_match', even_lim == Fraction(1132240060, 99 * 10**8) and even_lim > Fraction(11435, 100000))
    e.check('thm2b_odd_liminf_match', odd_lim == Fraction(176880848, 99 * 10**8) and odd_lim > Fraction(1786, 100000))

    b16 = lean_finite_even_bound(even_lim, 8)
    b20 = lean_finite_even_bound(even_lim, 10)
    b19 = lean_finite_odd_bound(odd_lim, 9)
    e.check('thm2b_finite_floors_match',
            b16 >= Fraction(11275, 100000)
            and b20 >= Fraction(11434, 100000)
            and b19 >= Fraction(1781, 100000))

    e_frac = Fraction(11435, 100000)
    o_frac = Fraction(1786, 100000)
    env_even = (10 * e_frac + o_frac) / (11 * (10 - 9 * o_frac))
    env_odd = (10 * o_frac + e_frac) / (11 * (10 - 9 * e_frac))
    global_floor = min(env_even, env_odd)
    e.check('thm2b_envelope_exact',
            env_even == Fraction(58068, 5411593) and env_odd == Fraction(837, 281941))
    e.check('thm2b_global_floor_exact', global_floor == Fraction(837, 281941))

    e.emit('thm2b_even_raw_dec', floor_dec(even_lim, 6),
           note='Outward-safe truncated decimal lower bound for Lean L_even = 1132240060/(99*10^8)')
    e.emit('thm2b_odd_raw_dec', floor_dec(odd_lim, 6),
           note='Outward-safe truncated decimal lower bound for Lean L_odd = 176880848/(99*10^8)')
    e.emit('thm2b_fin16_dec', floor_dec(b16, 6),
           note='Outward-safe truncated Lean finite bound at h=8 (D=16)')
    e.emit('thm2b_fin20_dec', floor_dec(b20, 6),
           note='Outward-safe truncated Lean finite bound at h=10 (D=20)')
    e.emit('thm2b_fin19_dec', floor_dec(b19, 6),
           note='Outward-safe truncated Lean finite bound at h=9 (D=19)')
    e.emit('thm2b_env_even_dec', floor_dec(env_even, 6),
           note='Outward-safe truncated decimal lower bound for 58068/5411593')
    e.emit('thm2b_env_odd_dec', floor_dec(env_odd, 7),
           note='Outward-safe truncated decimal lower bound for 837/281941')
    e.emit('thm2b_even_last_band', floor_dec(even_bands[9], 5),
           note='Outward-safe truncated Band 9 ([0.91, 1.00)) Lean even-shell surplus')
    e.emit('thm2b_odd_top_band', floor_dec(odd_bands[0], 5),
           note='Outward-safe truncated Band 0 ([0.10, 0.19)) Lean odd-shell surplus')
    e.emit('thm2b_density_gain', floor_dec(global_floor / Fraction(3, 5500), 2),
           note='Outward-safe truncated improvement factor from 3/5500 to 837/281941')

    e.save()


if __name__ == '__main__':
    main()
