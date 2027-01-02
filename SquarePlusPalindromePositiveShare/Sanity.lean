/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquarePlusPalindromePositiveShare
public import Mathlib.Tactic.NormNum

/-!
# Sanity checks for `SquarePlusPalindromePositiveShare`

Affirmative and negative kernel-checked tests for the library's copies of all 13 definitions in `Challenge.lean`,
plus exact canonical hypothesis-satisfiability witnesses (and binder-inhabitation checks) for all 17 binder-bearing specification theorems.
Zero `sorry`, zero `native_decide`.

Generated and checked by AI systems.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SquarePlusPalindromePositiveShare.Sanity

open SquarePlusPalindromePositiveShare

/-- Decidable characterization of `IsPal P` via list reversal. -/
theorem isPal_iff (P : ℕ) : IsPal P ↔ (Nat.digits 10 P).reverse = Nat.digits 10 P :=
  List.Palindrome.iff_reverse_eq

/-- Fast decidable characterization of `InR n` via single-variable root search `k ≤ n`. -/
theorem inR_iff_bounded (n : ℕ) :
    InR n ↔ ∃ k ∈ Finset.range (n + 1),
      k ^ 2 ≤ n ∧ (Nat.digits 10 (n - k ^ 2)).reverse = Nat.digits 10 (n - k ^ 2) := by
  constructor
  · rintro ⟨k, P, hP, hsum⟩
    have hk : k ≤ n := by
      have : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_self k
      omega
    have hsub : n - k ^ 2 = P := by omega
    refine ⟨k, Finset.mem_range.mpr (by omega), by omega, ?_⟩
    rw [hsub]
    exact (isPal_iff P).mp hP
  · rintro ⟨k, _, hle, hpal⟩
    exact ⟨k, n - k ^ 2, (isPal_iff (n - k ^ 2)).mpr hpal, by omega⟩

/-! ### `IsPal`, `InR`, `InE` affirmative and negative tests -/

theorem isPal_0 : IsPal 0 := (isPal_iff 0).mpr (by decide)
theorem isPal_121 : IsPal 121 := (isPal_iff 121).mpr (by decide)
theorem not_isPal_12 : ¬ IsPal 12 := fun h => by have := (isPal_iff 12).mp h; revert this; decide

theorem inR_34 : InR 34 := ⟨5, 9, (isPal_iff 9).mpr (by decide), by decide⟩
theorem not_inR_35 : ¬ InR 35 := by
  rw [inR_iff_bounded]; decide

theorem inE_35 : InE 35 := ⟨by decide, not_inR_35⟩
theorem inE_61 : InE 61 := ⟨by decide, by rw [inR_iff_bounded]; decide⟩
theorem not_inE_0 : ¬ InE 0 := fun h => by have := h.1; omega
theorem not_inE_34 : ¬ InE 34 := fun h => h.2 inR_34

/-! ### `S`, `B`, `nonSqMod11`, `rootClassesMod11` tests -/

theorem S_1_eq : S 1 = 10 := rfl
theorem S_1_ne : S 1 ≠ 11 := by decide

theorem B_1_eq : B 1 = 100 := rfl
theorem B_1_ne : B 1 ≠ 10 := by decide

theorem mem_nonSqMod11_2 : 2 ∈ nonSqMod11 := by decide
theorem not_mem_nonSqMod11_1 : 1 ∉ nonSqMod11 := by decide

theorem rootClassesMod11_0_eq : rootClassesMod11 0 = 0 := by decide
theorem rootClassesMod11_1_ne : rootClassesMod11 1 ≠ 0 := by decide

/-! ### `upperStripE`, `shellE`, `Ecount`, `digitShare` tests -/

theorem mem_upperStripE_1_61 : 61 ∈ upperStripE 1 := by
  simp only [upperStripE, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by decide, by decide, inE_61⟩

theorem not_mem_upperStripE_1_50 : 50 ∉ upperStripE 1 := by
  simp only [upperStripE, Finset.mem_filter]
  rintro ⟨-, -, -, hE⟩
  exact hE.2 ⟨7, 1, (isPal_iff 1).mpr (by decide), by decide⟩

theorem mem_shellE_1_35 : 35 ∈ shellE 1 := by
  simp only [shellE, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by decide, inE_35⟩

theorem not_mem_shellE_1_34 : 34 ∉ shellE 1 := by
  simp only [shellE, Finset.mem_filter]
  rintro ⟨-, -, hE⟩
  exact not_inE_34 hE

theorem Ecount_35_pos : 1 ≤ Ecount 35 := by
  classical
  rw [Ecount]
  exact Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩, inE_35⟩⟩

theorem Ecount_34_ne_one : Ecount 34 ≠ 1 := by
  classical
  have hzero : Ecount 34 = 0 := by
    rw [Ecount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro n hn hE
    have hall : ∀ m ∈ Finset.Icc 1 34,
        ∃ k ∈ Finset.range (m + 1),
          k ^ 2 ≤ m ∧ (Nat.digits 10 (m - k ^ 2)).reverse = Nat.digits 10 (m - k ^ 2) := by
      decide
    exact hE.2 ((inR_iff_bounded n).mpr (hall n hn))
  omega

theorem digitShare_1_eq_zero : digitShare 1 = 0 := by
  classical
  rw [digitShare]
  have hzero : (@Finset.filter ℕ InE (Classical.decPred _) (Finset.Ico (10 ^ (1 - 1)) (10 ^ 1))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro n hn hE
    have hpal : ∀ m ∈ Finset.Ico 1 10, (Nat.digits 10 m).reverse = Nat.digits 10 m := by decide
    exact hE.2 ⟨0, n, (isPal_iff n).mpr (hpal n hn), by simp⟩
  rw [hzero]
  norm_num

theorem digitShare_2_ne_zero : digitShare 2 ≠ 0 := by
  classical
  rw [digitShare]
  have hpos : 0 < (@Finset.filter ℕ InE (Classical.decPred _) (Finset.Ico (10 ^ (2 - 1)) (10 ^ 2))).card :=
    Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by decide, by decide⟩, inE_35⟩⟩
  have hnum : (0 : ℝ) < (((@Finset.filter ℕ InE (Classical.decPred _)
      (Finset.Ico (10 ^ (2 - 1)) (10 ^ 2))).card : ℕ) : ℝ) := by
    exact_mod_cast hpos
  have hden : (0 : ℝ) < ((9 * 10 ^ (2 - 1) : ℕ) : ℝ) := by norm_num
  exact (div_pos hnum hden).ne'

/-! ### `oddLeadPals` and `fixedPrefixPals` tests -/

theorem mem_oddLeadPals_101 : 101 ∈ oddLeadPals 1 {1} := by
  simp only [oddLeadPals, Finset.mem_filter]
  exact ⟨by decide, (isPal_iff 101).mpr (by decide), by decide⟩

theorem not_mem_oddLeadPals_202 : 202 ∉ oddLeadPals 1 {1} := by
  simp only [oddLeadPals, Finset.mem_filter]
  rintro ⟨-, -, hmod⟩
  revert hmod; decide

theorem mem_fixedPrefixPals_121 : 121 ∈ fixedPrefixPals 1 1 (fun _ => 1) := by
  simp only [fixedPrefixPals, Finset.mem_filter]
  refine ⟨by decide, (isPal_iff 121).mpr (by decide), fun i => ?_⟩
  have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
  subst hi
  decide

theorem not_mem_fixedPrefixPals_212 : 212 ∉ fixedPrefixPals 1 1 (fun _ => 1) := by
  simp only [fixedPrefixPals, Finset.mem_filter]
  rintro ⟨-, -, hpref⟩
  have h0 := hpref ⟨0, by decide⟩
  revert h0; decide

/-! ### Kernel-bound hypothesis-satisfiability witnesses (and binder-inhabitation checks) for all 17 binder-bearing specification theorems -/

theorem lemma1_1_even_pal_dvd_11_nonvacuous :
    ∃ (P : ℕ) (_ : IsPal P) (_ : Even (Nat.digits 10 P).length), True :=
  ⟨22, (isPal_iff 22).mpr (by decide), ⟨1, by decide⟩, trivial⟩

theorem lemma1_2_eligible_pal_nonvacuous :
    ∃ (h n k P : ℕ) (_ : 1 ≤ h) (_ : B h ≤ 2 * n) (_ : n < B h)
      (_ : n % 11 ∈ nonSqMod11) (_ : IsPal P) (_ : k ^ 2 + P = n), True :=
  ⟨1, 50, 7, 1, le_rfl, by decide, by decide, by decide, (isPal_iff 1).mpr (by decide), by decide, trivial⟩

theorem lemma1_2_eligible_count_nonvacuous :
    ∃ (h : ℕ) (_ : 1 ≤ h), True :=
  ⟨1, le_rfl, trivial⟩

theorem lemma1_3_root_span_nonvacuous :
    ∃ (s P k₁ k₂ : ℕ) (_ : 10 * P < s ^ 2) (_ : s ^ 2 ≤ 2 * (k₁ ^ 2 + P))
      (_ : k₂ ^ 2 + P < s ^ 2) (_ : k₁ < k₂), True :=
  ⟨10, 1, 7, 8, by decide, by decide, by decide, by decide, trivial⟩

theorem lemma1_4_root_classes_le_nonvacuous :
    ∃ (_ : ℕ), True :=
  ⟨0, trivial⟩

theorem theorem1_a_nonvacuous :
    ∃ (h : ℕ) (_ : 1 ≤ h), True :=
  ⟨1, le_rfl, trivial⟩

theorem theorem1_b_nat_nonvacuous :
    ∃ (h X : ℕ) (_ : 1 ≤ h) (_ : B h ≤ X), True :=
  ⟨1, 100, le_rfl, by decide, trivial⟩

theorem theorem1_b_real_nonvacuous :
    ∃ (X : ℝ) (_ : 100 ≤ X), True :=
  ⟨100, le_rfl, trivial⟩

theorem lemma2_1_block_nonvacuous :
    ∃ (j : ℕ) (A : Finset ℕ) (_ : 1 ≤ j) (_ : A.Nonempty) (_ : A ⊆ Finset.Icc 1 9), True :=
  ⟨1, {1}, le_rfl, Finset.singleton_nonempty 1, by decide, trivial⟩

theorem lemma2_1_one_digit_nonvacuous :
    ∃ (r : ℕ) (_ : r < 11), True :=
  ⟨0, by decide, trivial⟩

theorem lemma2_1_fixed_prefix_nonvacuous :
    ∃ (j t : ℕ) (pref : Fin t → ℕ) (_ : 1 ≤ t) (_ : t ≤ j)
      (_ : ∀ (h : 0 < t), 1 ≤ pref ⟨0, h⟩ ∧ pref ⟨0, h⟩ ≤ 9)
      (_ : ∀ i : Fin t, pref i ≤ 9), True :=
  ⟨1, 1, fun _ => 1, le_rfl, le_rfl, fun _ => ⟨le_rfl, show (1 : ℕ) ≤ 9 by decide⟩,
    fun _ => show (1 : ℕ) ≤ 9 by decide, trivial⟩

theorem theorem2_a_tight_nonvacuous :
    ∃ (h : ℕ) (_ : 4 ≤ h), True :=
  ⟨4, le_rfl, trivial⟩

theorem theorem2_a_source_nonvacuous :
    ∃ (h : ℕ) (_ : 4 ≤ h), True :=
  ⟨4, le_rfl, trivial⟩

theorem theorem2_b_finite_even_16_nonvacuous :
    ∃ (h : ℕ) (_ : 8 ≤ h), True :=
  ⟨8, le_rfl, trivial⟩

theorem theorem2_b_finite_even_20_nonvacuous :
    ∃ (h : ℕ) (_ : 10 ≤ h), True :=
  ⟨10, le_rfl, trivial⟩

theorem theorem2_b_finite_odd_19_nonvacuous :
    ∃ (h : ℕ) (_ : 9 ≤ h), True :=
  ⟨9, le_rfl, trivial⟩

theorem theorem2_b_shell_floors_to_density_nonvacuous :
    ∃ (e o : ℝ) (_ : 0 < e) (_ : 0 < o)
      (_ : e ≤ Filter.liminf (fun h : ℕ => digitShare (2 * h)) Filter.atTop)
      (_ : o ≤ Filter.liminf (fun h : ℕ => digitShare (2 * h + 1)) Filter.atTop), True :=
  ⟨11435 / 100000, 1786 / 100000, by norm_num, by norm_num,
    theorem2_b_even_liminf, theorem2_b_odd_liminf, trivial⟩

end SquarePlusPalindromePositiveShare.Sanity
