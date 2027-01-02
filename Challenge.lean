/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Nat.Digits.Div
public import Mathlib.Data.Finset.Interval
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Statements for `SquarePlusPalindromePositiveShare`: Integers not representable as a square plus a palindrome

Statement-first specification for the definitions and bounds in §§2–4 of the
current paper on the exception set `E` of positive integers not expressible as a
square plus a base-10 palindrome. The lemma and theorem identifiers below use
companion numbering:

* Lemma 1.1 (`lemma1_1_even_pal_dvd_11`): every even-length base-10 palindrome is
  divisible by 11 (the library applies Mathlib `Nat.eleven_dvd_of_palindrome`).
  Both §2 and Lean give zero the empty digit list of length `0`. Zero is a
  palindrome divisible by `11`. Eligibility in Lemma 1.2 requires a positive
  palindrome (`1 ≤ P`).
* Lemma 1.2 (`lemma1_2_eligible_pal`, `lemma1_2_eligible_count`): eligible palindromes
  in the upper strip have odd length, `1 ≤ P < B/10`, and number exactly `S - 1`.
* Lemma 1.3 (`lemma1_3_root_span`): square-root-free root span `60 * k₂ < 19 * s + 60 * k₁`.
* Lemma 1.4 (`lemma1_4_root_classes_table`, `lemma1_4_root_classes_le`): root-class counts
  `g_r` modulo 11 equal `[0, 6, 5, 6, 6, 6, 5, 5, 5, 6, 5]` and satisfy `g_r ≤ 6`.
* Theorem 1(a)–(d) (`theorem1_a`, `theorem1_b_nat`, `theorem1_b_real`, `theorem1_c`,
  `theorem1_d`): strip bound, both `ℕ` and exact `ℝ` (`Real.sqrt`) cumulative bounds,
  lower density `≥ 3/5500`, and even-digit shell share `liminf ≥ 2/33`.
* Lemma 2.1 (`lemma2_1_block`, `lemma2_1_one_digit`, `lemma2_1_fixed_prefix`):
  equidistribution modulo 11 of odd-length palindromes (block form `|11·c - |Π|| ≤ 11`,
  one-digit form, and fixed-prefix form `|11·c - |Π|| ≤ 10`).
* Theorem 2(a) (`theorem2_a_tight`, `theorem2_a_source`, `theorem2_a_liminf`):
  both the tight derived bracket (keeping `M₁ = S/2 - 1` exact) and the exact source
  statement bracket, plus the even-digit shell share `liminf ≥ 1/40`.
* Theorem 2(b) (`theorem2_b_finite_even_16`, `theorem2_b_finite_even_20`,
  `theorem2_b_finite_odd_19`, `theorem2_b_even_liminf`, `theorem2_b_odd_liminf`,
  `theorem2_b_shell_floors_to_density`, `theorem2_b_lower_density`):
  10-band × 110-residue partition floors for even and odd digit lengths, finite floors
  from `D = 16, 19, 20` onward, general shell-floors-to-lower-density envelope, and
  lower asymptotic density `≥ 837/281941`.

Generated and checked by AI systems.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SquarePlusPalindromePositiveShare

/-- `IsPal P` says `P` is a base-10 palindrome (`Nat.digits 10 P` reads the same reversed).
Note: `Nat.digits 10 0 = []` is palindromic of length `0`. -/
def IsPal (P : ℕ) : Prop :=
  (Nat.digits 10 P).Palindrome

/-- `InR n` says `n` is a square plus a base-10 palindrome (`n = k^2 + P`). -/
def InR (n : ℕ) : Prop :=
  ∃ k P : ℕ, IsPal P ∧ k ^ 2 + P = n

/-- `InE n` says `n` is a positive integer not expressible as a square plus a palindrome. -/
def InE (n : ℕ) : Prop :=
  0 < n ∧ ¬ InR n

/-- Scale `S(h) = 10^h`. -/
def S (h : ℕ) : ℕ :=
  10 ^ h

/-- Shell upper endpoint `B(h) = 100^h = S(h)^2`. -/
def B (h : ℕ) : ℕ :=
  100 ^ h

/-- The set `N = {2, 6, 7, 8, 10}` of nonzero quadratic non-residues modulo 11. -/
def nonSqMod11 : Finset ℕ :=
  {2, 6, 7, 8, 10}

/-- `rootClassesMod11 r` is `g_r`: the number of `a ∈ {0, ..., 10}` with `a^2 + r (mod 11) ∈ N`. -/
def rootClassesMod11 (r : ℕ) : ℕ :=
  ((Finset.range 11).filter (fun a => (a ^ 2 + r) % 11 ∈ nonSqMod11)).card

/-- Elements of `E` in the upper strip `[B/2, B)` with residue modulo 11 in `N`
(written division-free as `B ≤ 2 * n ∧ n < B`, equivalent to `Ico (B/2) B` for `h ≥ 1`). -/
noncomputable def upperStripE (h : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun n => B h ≤ 2 * n ∧ n % 11 ∈ nonSqMod11 ∧ InE n)
    (Classical.decPred _) (Finset.range (B h))

/-- Elements of `E` in the `2h`-digit shell `[B/10, B)`
(written division-free as `B ≤ 10 * n ∧ n < B`, equivalent to `Ico (B/10) B` for `h ≥ 1`). -/
noncomputable def shellE (h : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun n => B h ≤ 10 * n ∧ InE n)
    (Classical.decPred _) (Finset.range (B h))

/-- Cumulative count `|E ∩ [1, X]|`. -/
noncomputable def Ecount (X : ℕ) : ℕ :=
  (@Finset.filter ℕ InE (Classical.decPred _) (Finset.Icc 1 X)).card

/-- Share `s(D)` of the `D`-digit integers `[10^(D-1), 10^D)` that lie in `E` (for `D ≥ 1`). -/
noncomputable def digitShare (D : ℕ) : ℝ :=
  (((@Finset.filter ℕ InE (Classical.decPred _)
    (Finset.Ico (10 ^ (D - 1)) (10 ^ D))).card : ℕ) : ℝ) / ((9 * 10 ^ (D - 1) : ℕ) : ℝ)

/-- Palindromes of decimal length `2j + 1` whose leading (equivalently units) digit lies in `A`. -/
noncomputable def oddLeadPals (j : ℕ) (A : Finset ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun P => IsPal P ∧ P % 10 ∈ A) (Classical.decPred _)
    (Finset.Ico (10 ^ (2 * j)) (10 ^ (2 * j + 1)))

/-- Palindromes of decimal length `2j + 1` whose first (equivalently last) `t` digits
equal `pref`. -/
noncomputable def fixedPrefixPals (j t : ℕ) (pref : Fin t → ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun P => IsPal P ∧ ∀ i : Fin t, (Nat.digits 10 P)[i.1]? = some (pref i))
    (Classical.decPred _) (Finset.Ico (10 ^ (2 * j)) (10 ^ (2 * j + 1)))

/-! ### Section 1: Lemmas 1.1–1.4 and Theorem 1 -/

/-- **Lemma 1.1**: every base-10 palindrome of even length is divisible by 11. -/
theorem lemma1_1_even_pal_dvd_11 (P : ℕ) (hP : IsPal P)
    (heven : Even (Nat.digits 10 P).length) : 11 ∣ P := by
  sorry

/-- **Lemma 1.2 (structure)**: any palindrome `P` occurring in a representation `n = k^2 + P`
of an upper-strip element with `n mod 11 ∈ N` has odd length, `1 ≤ P < B/10`, and
`B/2 - P ≤ k^2 < B - P`. -/
theorem lemma1_2_eligible_pal (h n k P : ℕ) (hh : 1 ≤ h)
    (hlo : B h ≤ 2 * n) (hhi : n < B h) (hmod : n % 11 ∈ nonSqMod11)
    (hP : IsPal P) (hsum : k ^ 2 + P = n) :
    Odd (Nat.digits 10 P).length ∧ 1 ≤ P ∧ 10 * P < B h ∧
      B h ≤ 2 * (k ^ 2 + P) ∧ k ^ 2 + P < B h := by
  sorry

/-- **Lemma 1.2 (count)**: for every `h ≥ 1`, there are exactly `S(h) - 1` eligible
positive odd-length palindromes strictly below `B(h)/10`. -/
theorem lemma1_2_eligible_count (h : ℕ) (hh : 1 ≤ h) :
    (@Finset.filter ℕ
      (fun P => 10 * P < B h ∧ IsPal P ∧ 1 ≤ P ∧ Odd (Nat.digits 10 P).length)
      (Classical.decPred _) (Finset.range (B h))).card + 1 =
      S h := by
  sorry

/-- **Lemma 1.3 (root span, square-root-free)**: for natural numbers `s, P, k₁, k₂` with
`10 * P < s^2`, if `k₁ < k₂` satisfy `s^2 ≤ 2 * (k₁^2 + P)` and `k₂^2 + P < s^2`, then
`60 * k₂ < 19 * s + 60 * k₁`. -/
theorem lemma1_3_root_span (s P k₁ k₂ : ℕ) (hP : 10 * P < s ^ 2)
    (h1 : s ^ 2 ≤ 2 * (k₁ ^ 2 + P)) (h2 : k₂ ^ 2 + P < s ^ 2) (hlt : k₁ < k₂) :
    60 * k₂ < 19 * s + 60 * k₁ := by
  sorry

/-- **Lemma 1.4 (table)**: `(g_0, ..., g_10) = (0, 6, 5, 6, 6, 6, 5, 5, 5, 6, 5)`. -/
theorem lemma1_4_root_classes_table :
    (List.range 11).map rootClassesMod11 = [0, 6, 5, 6, 6, 6, 5, 5, 5, 6, 5] := by
  sorry

/-- **Lemma 1.4 (bound)**: `g_r ≤ 6` for every `r`. -/
theorem lemma1_4_root_classes_le (r : ℕ) : rootClassesMod11 r ≤ 6 := by
  sorry

/-- **Theorem 1(a)**: for every `h ≥ 1`, the upper strip `[B/2, B)` contains at least
`(3/55) B - (641/110) S + 1` elements of `E` with residue modulo 11 in `N`. -/
theorem theorem1_a (h : ℕ) (hh : 1 ≤ h) :
    6 * B h + 110 ≤ 110 * (upperStripE h).card + 641 * S h := by
  sorry

/-- **Theorem 1(b) (`ℕ` step form)**: for `h ≥ 1` and `100^h ≤ X`,
`110 * |E ∩ [1, X]| + 641 * 10^h ≥ 6 * 100^h + 110`. -/
theorem theorem1_b_nat (h X : ℕ) (hh : 1 ≤ h) (hX : B h ≤ X) :
    6 * B h + 110 ≤ 110 * Ecount X + 641 * S h := by
  sorry

/-- **Theorem 1(b) (`ℝ` smooth form)**: for every real `X ≥ 100`,
`|E ∩ [1, ⌊X⌋]| ≥ (3/5500) X - (641/110) √X + 1`. -/
theorem theorem1_b_real (X : ℝ) (hX : 100 ≤ X) :
    (3 / 5500 : ℝ) * X - (641 / 110 : ℝ) * Real.sqrt X + 1 ≤ (Ecount ⌊X⌋₊ : ℝ) := by
  sorry

/-- **Theorem 1(c)**: the lower density of `E` is at least `3/5500`. -/
theorem theorem1_c :
    (3 / 5500 : ℝ) ≤ Filter.liminf (fun X : ℕ => (Ecount X : ℝ) / (X : ℝ)) Filter.atTop := by
  sorry

/-- **Theorem 1(d)**: the `liminf`, over even `D`, of the share of `D`-digit integers in `E`
is at least `2/33`. -/
theorem theorem1_d :
    (2 / 33 : ℝ) ≤ Filter.liminf (fun h : ℕ => digitShare (2 * h)) Filter.atTop := by
  sorry

/-! ### Section 2: Lemma 2.1 and Theorem 2(a) -/

/-- **Lemma 2.1 (block form)**: for `j ≥ 1` and nonempty `A ⊆ {1, ..., 9}`,
`|Π| = |A| · 10^j` and `|11 · #{P ∈ Π : P ≡ r (mod 11)} - |Π|| ≤ 11` for every `r < 11`. -/
theorem lemma2_1_block (j : ℕ) (A : Finset ℕ) (hj : 1 ≤ j)
    (hA_ne : A.Nonempty) (hA_sub : A ⊆ Finset.Icc 1 9) :
    (oddLeadPals j A).card = A.card * 10 ^ j ∧
      ∀ r : ℕ, r < 11 →
        |11 * (((oddLeadPals j A).filter (fun P => P % 11 = r)).card : ℤ) -
          ((oddLeadPals j A).card : ℤ)| ≤ 11 := by
  sorry

/-- **Lemma 2.1 (one-digit form)**: both `{0, ..., 9}` and `{1, ..., 9}` have residue-class
deviations modulo 11 at most `1` (`|11 · c - |Π|| ≤ 11`). -/
theorem lemma2_1_one_digit (r : ℕ) (hr : r < 11) :
    |11 * (((Finset.range 10).filter (fun P => P % 11 = r)).card : ℤ) - 10| ≤ 11 ∧
    |11 * (((Finset.Icc 1 9).filter (fun P => P % 11 = r)).card : ℤ) - 9| ≤ 11 := by
  sorry

/-- **Lemma 2.1 (fixed-prefix form)**: fixing the first (and last) `t` digits (`1 ≤ t ≤ j`)
with leading digit in `1..9` yields `10^(j + 1 - t)` palindromes with residue-class
deviation modulo 11 at most `10/11` (`|11 · c - |Π|| ≤ 10`). -/
theorem lemma2_1_fixed_prefix (j t : ℕ) (pref : Fin t → ℕ)
    (ht1 : 1 ≤ t) (htj : t ≤ j)
    (h0 : ∀ (h : 0 < t), 1 ≤ pref ⟨0, h⟩ ∧ pref ⟨0, h⟩ ≤ 9)
    (hd : ∀ i : Fin t, pref i ≤ 9) :
    (fixedPrefixPals j t pref).card = 10 ^ (j + 1 - t) ∧
      ∀ r : ℕ, r < 11 →
        |11 * (((fixedPrefixPals j t pref).filter (fun P => P % 11 = r)).card : ℤ) -
          ((fixedPrefixPals j t pref).card : ℤ)| ≤ 10 := by
  sorry

/-- **Theorem 2(a) (tight proof constant)**: keeping `M₁ = S/2 - 1` exact gives
`4400 * |shellE h| + (16544 * h + 41374) * S + 242000 * h + 242000 ≥ 99 * B` for `h ≥ 4`. -/
theorem theorem2_a_tight (h : ℕ) (hh : 4 ≤ h) :
    99 * B h ≤ 4400 * (shellE h).card + (16544 * h + 41374) * S h +
      242000 * h + 242000 := by
  sorry

/-- **Theorem 2(a) (source statement constant)**: for `h ≥ 4`,
`400 * |shellE h| + (1504 * h + 3898) * S + 22000 * h + 24000 ≥ 9 * B` (exact match to
the companion write-up's `(9/400) B - [5S + 55(h + 1) + 5 + 5(0.752 h + 0.949) S]`
cleared by `400`). -/
theorem theorem2_a_source (h : ℕ) (hh : 4 ≤ h) :
    9 * B h ≤ 400 * (shellE h).card + (1504 * h + 3898) * S h +
      22000 * h + 24000 := by
  sorry

/-- **Theorem 2(a) (`liminf` corollary)**: the `liminf`, over even `D`, of the share of
`D`-digit integers in `E` is at least `1/40`. -/
theorem theorem2_a_liminf :
    (1 / 40 : ℝ) ≤ Filter.liminf (fun h : ℕ => digitShare (2 * h)) Filter.atTop := by
  sorry

/-! ### Section 3: Theorem 2(b) -/

/-- **Theorem 2(b) (finite even floor at `D = 16` and all larger even `D`)**:
for every `h ≥ 8`, `s(2h) ≥ 11275/100000`. -/
theorem theorem2_b_finite_even_16 (h : ℕ) (hh : 8 ≤ h) :
    (11275 / 100000 : ℝ) ≤ digitShare (2 * h) := by
  sorry

/-- **Theorem 2(b) (finite even floor at `D = 20` and all larger even `D`)**:
for every `h ≥ 10`, `s(2h) ≥ 11434/100000`. -/
theorem theorem2_b_finite_even_20 (h : ℕ) (hh : 10 ≤ h) :
    (11434 / 100000 : ℝ) ≤ digitShare (2 * h) := by
  sorry

/-- **Theorem 2(b) (finite odd floor at `D = 19` and all larger odd `D`)**:
for every `h ≥ 9`, `s(2h + 1) ≥ 1781/100000`. -/
theorem theorem2_b_finite_odd_19 (h : ℕ) (hh : 9 ≤ h) :
    (1781 / 100000 : ℝ) ≤ digitShare (2 * h + 1) := by
  sorry

/-- **Theorem 2(b) (even-shell `liminf`)**:
`liminf_{h → ∞} s(2h) ≥ 11435/100000`. -/
theorem theorem2_b_even_liminf :
    (11435 / 100000 : ℝ) ≤ Filter.liminf (fun h : ℕ => digitShare (2 * h)) Filter.atTop := by
  sorry

/-- **Theorem 2(b) (odd-shell `liminf`)**:
`liminf_{h → ∞} s(2h + 1) ≥ 1786/100000`. -/
theorem theorem2_b_odd_liminf :
    (1786 / 100000 : ℝ) ≤ Filter.liminf (fun h : ℕ => digitShare (2 * h + 1)) Filter.atTop := by
  sorry

/-- **Theorem 2(b) (shell-floors-to-lower-density envelope)**:
if the even- and odd-digit shell shares have `liminf` at least `e > 0` and `o > 0`, then the
lower asymptotic density of `E` is at least
`min ((10 * e + o) / (11 * (10 - 9 * o))) ((10 * o + e) / (11 * (10 - 9 * e)))`. -/
theorem theorem2_b_shell_floors_to_density (e o : ℝ)
    (he0 : 0 < e) (ho0 : 0 < o)
    (he : e ≤ Filter.liminf (fun h : ℕ => digitShare (2 * h)) Filter.atTop)
    (ho : o ≤ Filter.liminf (fun h : ℕ => digitShare (2 * h + 1)) Filter.atTop) :
    min ((10 * e + o) / (11 * (10 - 9 * o))) ((10 * o + e) / (11 * (10 - 9 * e))) ≤
      Filter.liminf (fun X : ℕ => (Ecount X : ℝ) / (X : ℝ)) Filter.atTop := by
  sorry

/-- **Theorem 2(b) (lower asymptotic density `837/281941`)**:
the lower asymptotic density of `E` is at least `837/281941` (about `0.0029687`). -/
theorem theorem2_b_lower_density :
    (837 / 281941 : ℝ) ≤ Filter.liminf (fun X : ℕ => (Ecount X : ℝ) / (X : ℝ)) Filter.atTop := by
  sorry

end SquarePlusPalindromePositiveShare
