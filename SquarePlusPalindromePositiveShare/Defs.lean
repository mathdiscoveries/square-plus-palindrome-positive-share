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
# Core definitions for `SquarePlusPalindromePositiveShare`

Verbatim copy of the 13 definitions in `Challenge.lean`, shared across the proved library.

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

end SquarePlusPalindromePositiveShare
