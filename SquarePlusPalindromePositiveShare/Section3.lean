/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquarePlusPalindromePositiveShare.Section2
public import SquarePlusPalindromePositiveShare.Section3CertEven
public import SquarePlusPalindromePositiveShare.Section3CertOdd
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Section 3: Theorem 2(b) (10-band × 110-residue partition floors and shell-to-density envelope)

Pure-kernel proofs of Section 3 of the companion write-up (Theorem 2(b)):
* Exact even- and odd-digit shell partition lower bounds for every `D ≥ 6` (`shell_partition_even`,
  `shell_partition_odd`), backed by the pure-kernel `rfl` certificates in `Section3CertEven.lean`
  and `Section3CertOdd.lean`.
* Finite floors `s(2h) ≥ 11275/100000` (`h ≥ 8`, `D ≥ 16`), `s(2h + 1) ≥ 1781/100000`
  (`h ≥ 9`, `D ≥ 19`), and `s(2h) ≥ 11434/100000` (`h ≥ 10`, `D ≥ 20`).
* Limiting shell floors `liminf s(2h) ≥ 11435/100000` and `liminf s(2h + 1) ≥ 1786/100000`.
* General shell-floors-to-lower-density envelope (`theorem2_b_shell_floors_to_density`) and the
  resulting lower asymptotic density bound `liminf E(X)/X ≥ 837/281941` (`theorem2_b_lower_density`).

Generated and checked by AI systems.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SquarePlusPalindromePositiveShare

open Sec3Cert

/-! ### Part A: Residue-class counting modulo `m` (`m = 110`) and CRT -/

lemma card_Ico_mod_eq_one (m x r : ℕ) (hm : 0 < m) (hr : r < m) :
    ((Finset.Ico x (x + m)).filter (fun k => k % m = r)).card = 1 := by
  let d := (r + m - x % m) % m
  have hd_lt : d < m := Nat.mod_lt _ hm
  have hx := Nat.mod_lt x hm
  have hmem : x + d ∈ (Finset.Ico x (x + m)).filter (fun k => k % m = r) := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    dsimp only [d]
    have h1 : (x + (r + m - x % m) % m) % m = (x % m + (r + m - x % m)) % m :=
      calc (x + (r + m - x % m) % m) % m
          = (x % m + (r + m - x % m) % m % m) % m := Nat.add_mod _ _ _
        _ = (x % m + (r + m - x % m) % m) % m := by rw [Nat.mod_mod]
        _ = (x % m % m + (r + m - x % m) % m) % m := by rw [Nat.mod_mod]
        _ = (x % m + (r + m - x % m)) % m := (Nat.add_mod _ _ _).symm
    rw [h1]
    have h2 : x % m + (r + m - x % m) = r + m := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  rw [Finset.card_eq_one]
  refine ⟨x + d, Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, ?_⟩⟩
  intro k hk
  rw [Finset.mem_filter, Finset.mem_Ico] at hk
  rcases hk with ⟨⟨hk1, hk2⟩, hkmod⟩
  have hkx : k - x < m := by omega
  have hdiff : (k - x) % m = d := by
    have h1 : (x % m + (k - x)) % m = r :=
      calc (x % m + (k - x)) % m
          = (x % m % m + (k - x) % m) % m := Nat.add_mod _ _ _
        _ = (x % m + (k - x) % m) % m := by rw [Nat.mod_mod]
        _ = (x + (k - x)) % m := (Nat.add_mod _ _ _).symm
        _ = k % m := by rw [show x + (k - x) = k by omega]
        _ = r := hkmod
    have h2 : ((x % m + (k - x)) + (m - x % m)) % m = (r + (m - x % m)) % m :=
      calc ((x % m + (k - x)) + (m - x % m)) % m
          = ((x % m + (k - x)) % m + (m - x % m) % m) % m := Nat.add_mod _ _ _
        _ = (r % m + (m - x % m) % m) % m := by rw [h1, Nat.mod_eq_of_lt hr]
        _ = (r + (m - x % m)) % m := (Nat.add_mod _ _ _).symm
    have h3 : (x % m + (k - x)) + (m - x % m) = (k - x) + m := by omega
    have h4 : r + (m - x % m) = r + m - x % m := by omega
    rw [h3, Nat.add_mod_right, h4] at h2
    exact h2
  rw [Nat.mod_eq_of_lt hkx] at hdiff
  omega

lemma card_Ico_mod_mul (m x q r : ℕ) (hm : 0 < m) (hr : r < m) :
    ((Finset.Ico x (x + m * q)).filter (fun k => k % m = r)).card = q := by
  induction q with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Ico x (x + m * (n + 1)) =
        Finset.Ico x (x + m * n) ∪ Finset.Ico (x + m * n) (x + m * n + m) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_Ico]
      have : m * (n + 1) = m * n + m := by ring
      omega
    have hdisj : Disjoint ((Finset.Ico x (x + m * n)).filter (fun k => k % m = r))
        ((Finset.Ico (x + m * n) (x + m * n + m)).filter (fun k => k % m = r)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk1 hk2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj,
      ih, card_Ico_mod_eq_one m _ r hm hr]

lemma card_Ico_mod110_ge (a b r : ℕ) (hab : a ≤ b) (hr : r < 110) :
    b - a ≤ 110 * (((Finset.Ico a b).filter (fun n => n % 110 = r)).card + 1) := by
  let q := (b - a) / 110
  have hsub : (Finset.Ico a (a + 110 * q)).filter (fun n => n % 110 = r) ⊆
      (Finset.Ico a b).filter (fun n => n % 110 = r) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
    refine ⟨⟨hn.1.1, ?_⟩, hn.2⟩
    have : 110 * q ≤ b - a := Nat.mul_div_le (b - a) 110
    omega
  have hle : q ≤ ((Finset.Ico a b).filter (fun n => n % 110 = r)).card := by
    rw [← card_Ico_mod_mul 110 a q r (by decide) hr]
    exact Finset.card_le_card hsub
  have hrem : b - a < 110 * (q + 1) := by
    dsimp only [q]
    have := Nat.div_add_mod (b - a) 110
    have := Nat.mod_lt (b - a) (by decide : 0 < 110)
    omega
  omega

lemma card_Icc_mod110_le (k₁ k₂ c : ℕ) (hle : k₁ ≤ k₂) (hc : c < 110) :
    110 * ((Finset.Icc k₁ k₂).filter (fun k => k % 110 = c)).card ≤ (k₂ - k₁) + 110 := by
  let q := (k₂ - k₁) / 110
  have hsub : (Finset.Icc k₁ k₂).filter (fun k => k % 110 = c) ⊆
      (Finset.Ico k₁ (k₁ + 110 * (q + 1))).filter (fun k => k % 110 = c) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hk.1.1, ?_⟩, hk.2⟩
    dsimp only [q]
    have := Nat.div_add_mod (k₂ - k₁) 110
    have := Nat.mod_lt (k₂ - k₁) (by decide : 0 < 110)
    omega
  have hcard : ((Finset.Icc k₁ k₂).filter (fun k => k % 110 = c)).card ≤ q + 1 := by
    calc ((Finset.Icc k₁ k₂).filter (fun k => k % 110 = c)).card
        ≤ ((Finset.Ico k₁ (k₁ + 110 * (q + 1))).filter (fun k => k % 110 = c)).card :=
          Finset.card_le_card hsub
      _ = q + 1 := card_Ico_mod_mul 110 k₁ (q + 1) c (by decide) hc
  have hq : 110 * q ≤ k₂ - k₁ := Nat.mul_div_le (k₂ - k₁) 110
  omega

lemma card_roots_mod110_real_le (K : Finset ℕ) (c : ℕ) (hc : c < 110) (W : ℝ) (hW0 : 0 ≤ W)
    (hspan : ∀ k₁ ∈ K, ∀ k₂ ∈ K, k₁ ≤ k₂ → (k₂ : ℝ) - (k₁ : ℝ) ≤ W) :
    ((K.filter (fun k => k % 110 = c)).card : ℝ) ≤ W / 110 + 1 := by
  by_cases hne : K.Nonempty
  · let k₁ := K.min' hne
    let k₂ := K.max' hne
    have hk₁ : k₁ ∈ K := Finset.min'_mem K hne
    have hk₂ : k₂ ∈ K := Finset.max'_mem K hne
    have hle : k₁ ≤ k₂ := Finset.min'_le K k₂ hk₂
    have hsub : K.filter (fun k => k % 110 = c) ⊆
        (Finset.Icc k₁ k₂).filter (fun k => k % 110 = c) := by
      intro k hk
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_Icc.mpr ⟨Finset.min'_le K k hk.1, Finset.le_max' K k hk.1⟩, hk.2⟩
    have hnat : 110 * (K.filter (fun k => k % 110 = c)).card ≤ (k₂ - k₁) + 110 :=
      le_trans (Nat.mul_le_mul_left 110 (Finset.card_le_card hsub)) (card_Icc_mod110_le k₁ k₂ c hle hc)
    have hreal : (110 : ℝ) * ((K.filter (fun k => k % 110 = c)).card : ℝ) ≤
        ((k₂ - k₁ : ℕ) : ℝ) + 110 := by exact_mod_cast hnat
    have hsub_r : ((k₂ - k₁ : ℕ) : ℝ) = (k₂ : ℝ) - (k₁ : ℝ) := Nat.cast_sub hle
    have hs := hspan k₁ hk₁ k₂ hk₂ hle
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp only [hne, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    linarith

def c11 (tgt r : ℕ) : ℕ :=
  ((Finset.range 11).filter (fun a => (a ^ 2 + r) % 11 = tgt % 11)).card

lemma c11Even_eq_c11_zero (tgt : ℕ) : c11Even tgt = c11 tgt 0 := by
  have hmod : c11Even tgt = c11Even (tgt % 11) := by
    simp only [c11Even, Nat.mod_mod]
  have hmod2 : c11 tgt 0 = c11 (tgt % 11) 0 := by
    simp only [c11, Nat.mod_mod]
  rw [hmod, hmod2]
  have htab : ∀ x < 11, c11Even x = c11 x 0 := by decide
  exact htab (tgt % 11) (Nat.mod_lt tgt (by decide))

lemma c10_eq_card (tgt s : ℕ) :
    c10 tgt s = ((Finset.range 10).filter (fun a => (a ^ 2 + s) % 10 = tgt % 10)).card := by
  have h1 : c10 tgt s = c10 (tgt % 10) (s % 10) := by
    simp only [c10, Nat.mod_mod]
    have : (tgt + 10 - s % 10) % 10 = (tgt % 10 + 10 - s % 10) % 10 := by
      have hs := Nat.mod_lt s (by decide : 0 < 10)
      omega
    rw [this]
  have h2 : ((Finset.range 10).filter (fun a => (a ^ 2 + s) % 10 = tgt % 10)).card =
      ((Finset.range 10).filter (fun a => (a ^ 2 + s % 10) % 10 = (tgt % 10) % 10)).card := by
    congr 1
    ext a
    have hmod : (a ^ 2 + s) % 10 = (a ^ 2 + s % 10) % 10 :=
      calc (a ^ 2 + s) % 10
          = (a ^ 2 % 10 + s % 10) % 10 := Nat.add_mod _ _ _
        _ = (a ^ 2 % 10 + s % 10 % 10) % 10 := by rw [Nat.mod_mod]
        _ = (a ^ 2 + s % 10) % 10 := (Nat.add_mod _ _ _).symm
    simp only [Finset.mem_filter, Nat.mod_mod, hmod]
  rw [h1, h2]
  have htab : ∀ x < 10, ∀ y < 10,
      c10 x y = ((Finset.range 10).filter (fun a => (a ^ 2 + y) % 10 = x % 10)).card := by decide
  exact htab (tgt % 10) (Nat.mod_lt tgt (by decide)) (s % 10) (Nat.mod_lt s (by decide))

lemma sum_c11_eq_11 (tgt : ℕ) : ∑ r ∈ Finset.range 11, c11 tgt r = 11 := by
  have hmod : ∑ r ∈ Finset.range 11, c11 tgt r = ∑ r ∈ Finset.range 11, c11 (tgt % 11) r := by
    refine Finset.sum_congr rfl fun r _ => by simp only [c11, Nat.mod_mod]
  rw [hmod]
  have htab : ∀ x < 11, ∑ r ∈ Finset.range 11, c11 x r = 11 := by decide
  exact htab (tgt % 11) (Nat.mod_lt tgt (by decide))

lemma mod110_eq_of_mod10_mod11 (x y : ℕ) (h10 : x % 10 = y % 10) (h11 : x % 11 = y % 11) :
    x % 110 = y % 110 := by
  set a := x % 110
  set b := y % 110
  have ha : a < 110 := Nat.mod_lt x (by decide)
  have hb : b < 110 := Nat.mod_lt y (by decide)
  have ha10 : a % 10 = x % 10 := Nat.mod_mod_of_dvd x (by decide)
  have hb10 : b % 10 = y % 10 := Nat.mod_mod_of_dvd y (by decide)
  have ha11 : a % 11 = x % 11 := Nat.mod_mod_of_dvd x (by decide)
  have hb11 : b % 11 = y % 11 := Nat.mod_mod_of_dvd y (by decide)
  have hda := Nat.div_add_mod a 11
  have hdb := Nat.div_add_mod b 11
  omega

lemma sum_c10_range10 (s : ℕ) (hs : s < 10) :
    ∑ r ∈ Finset.range 10, c10 r s = 10 := by
  have htab : ∀ y < 10, ∑ r ∈ Finset.range 10, c10 r y = 10 := by decide
  exact htab s hs

lemma sum_c11Even_range11 :
    ∑ r ∈ Finset.range 11, c11Even r = 11 := by decide

lemma c10_mod10 (tgt s : ℕ) : c10 tgt s = c10 (tgt % 10) s := by
  simp only [c10]
  have : (tgt + 10 - s % 10) % 10 = (tgt % 10 + 10 - s % 10) % 10 := by
    have := Nat.mod_lt s (by decide : 0 < 10); omega
  rw [this]

lemma c11Even_mod11 (tgt : ℕ) : c11Even tgt = c11Even (tgt % 11) := by
  simp only [c11Even, Nat.mod_mod]

lemma sum_range110_crt (f : ℕ → ℕ → ℕ) :
    ∑ tgt ∈ Finset.range 110, f (tgt % 10) (tgt % 11) =
      ∑ r10 ∈ Finset.range 10, ∑ r11 ∈ Finset.range 11, f r10 r11 := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun tgt _ => (tgt % 10, tgt % 11)) ?_ ?_ ?_ ?_
  · intro tgt _
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),
      Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩
  · intro t1 h1 t2 h2 heq
    have h10 : t1 % 10 = t2 % 10 := congrArg Prod.fst heq
    have h11 : t1 % 11 = t2 % 11 := congrArg Prod.snd heq
    have hmod := mod110_eq_of_mod10_mod11 t1 t2 h10 h11
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp h1), Nat.mod_eq_of_lt (Finset.mem_range.mp h2)] at hmod
    exact hmod
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    refine ⟨(11 * p.1 + 100 * p.2) % 110, Finset.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
    exact Prod.ext (by omega) (by omega)
  · intro _ _
    rfl

lemma sum_c10_mod110 (s : ℕ) (hs : s < 10) :
    ∑ tgt ∈ Finset.range 110, c10 tgt s = 110 := by
  have h1 : ∑ tgt ∈ Finset.range 110, c10 tgt s =
      ∑ tgt ∈ Finset.range 110, c10 (tgt % 10) s :=
    Finset.sum_congr rfl fun tgt _ => c10_mod10 tgt s
  rw [h1, sum_range110_crt (fun r10 _ => c10 r10 s)]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum,
    sum_c10_range10 s hs, Nat.reduceMul]

lemma sum_c10_c11Even_mod110 (s : ℕ) (hs : s < 10) :
    ∑ tgt ∈ Finset.range 110, c10 tgt s * c11Even tgt = 110 := by
  have h1 : ∑ tgt ∈ Finset.range 110, c10 tgt s * c11Even tgt =
      ∑ tgt ∈ Finset.range 110, c10 (tgt % 10) s * c11Even (tgt % 11) :=
    Finset.sum_congr rfl fun tgt _ => by rw [c10_mod10 tgt s, c11Even_mod11 tgt]
  rw [h1, sum_range110_crt (fun r10 r11 => c10 r10 s * c11Even r11)]
  simp only [← Finset.mul_sum, sum_c11Even_range11, ← Finset.sum_mul,
    sum_c10_range10 s hs, Nat.reduceMul]

/-- CRT factorization of mod-110 square root classes `(c^2 + P) ≡ tgt (mod 110)`. -/
lemma card_mod110_rootClasses (tgt P : ℕ) :
    ((Finset.range 110).filter (fun c => (c ^ 2 + P) % 110 = tgt % 110)).card =
      c10 tgt (P % 10) * c11 tgt (P % 11) := by
  rw [c10_eq_card, c11, ← Finset.card_product]
  refine Finset.card_bij (fun c _ => (c % 10, c % 11)) ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter, Finset.mem_range] at hc
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    have h10 : ((c % 10) ^ 2 + P % 10) % 10 = tgt % 10 := by
      have hsq : (c % 10) ^ 2 % 10 = c ^ 2 % 10 := by simp [sq, Nat.mul_mod]
      have hdiv : (c ^ 2 + P) % 10 = tgt % 10 := by
        rw [← Nat.mod_mod_of_dvd (c ^ 2 + P) (by decide : 10 ∣ 110), hc.2,
          Nat.mod_mod_of_dvd tgt (by decide : 10 ∣ 110)]
      rw [Nat.add_mod, hsq, Nat.mod_mod, ← Nat.add_mod]
      exact hdiv
    have h11 : ((c % 11) ^ 2 + P % 11) % 11 = tgt % 11 := by
      have hsq : (c % 11) ^ 2 % 11 = c ^ 2 % 11 := by simp [sq, Nat.mul_mod]
      have hdiv : (c ^ 2 + P) % 11 = tgt % 11 := by
        rw [← Nat.mod_mod_of_dvd (c ^ 2 + P) (by decide : 11 ∣ 110), hc.2,
          Nat.mod_mod_of_dvd tgt (by decide : 11 ∣ 110)]
      rw [Nat.add_mod, hsq, Nat.mod_mod, ← Nat.add_mod]
      exact hdiv
    exact ⟨⟨Nat.mod_lt _ (by decide), h10⟩, ⟨Nat.mod_lt _ (by decide), h11⟩⟩
  · intro c₁ h₁ c₂ h₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at h₁ h₂
    have h10 : c₁ % 10 = c₂ % 10 := congrArg Prod.fst heq
    have h11 : c₁ % 11 = c₂ % 11 := congrArg Prod.snd heq
    have hmod := mod110_eq_of_mod10_mod11 c₁ c₂ h10 h11
    rw [Nat.mod_eq_of_lt h₁.1, Nat.mod_eq_of_lt h₂.1] at hmod
    exact hmod
  · intro p hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range] at hp
    rcases hp with ⟨⟨ha, ha_eq⟩, ⟨hb, hb_eq⟩⟩
    let c := (11 * p.1 + 100 * p.2) % 110
    have hc10 : c % 10 = p.1 := by dsimp only [c]; omega
    have hc11 : c % 11 = p.2 := by dsimp only [c]; omega
    refine ⟨c, ?_, Prod.ext hc10 hc11⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (by decide), ?_⟩
    have h10 : (c ^ 2 + P) % 10 = tgt % 10 := by
      have hsq : c ^ 2 % 10 = p.1 ^ 2 % 10 := by rw [sq, sq, Nat.mul_mod, hc10]
      rw [Nat.add_mod, hsq, ← Nat.mod_mod P 10, ← Nat.add_mod]
      exact ha_eq
    have h11 : (c ^ 2 + P) % 11 = tgt % 11 := by
      have hsq : c ^ 2 % 11 = p.2 ^ 2 % 11 := by rw [sq, sq, Nat.mul_mod, hc11]
      rw [Nat.add_mod, hsq, ← Nat.mod_mod P 11, ← Nat.add_mod]
      exact hb_eq
    exact mod110_eq_of_mod10_mod11 _ _ h10 h11

/-! ### Part B: Square-root monotonicity and `validWit` bridge -/

lemma sqrt_diff_le_at_gridPt (L R p_lo p_hi p : ℝ)
    (hLR : L ≤ R) (hlo : p_lo ≤ p) (hhi : p ≤ p_hi) :
    Real.sqrt (max 0 (R - p)) - Real.sqrt (max 0 (L - p)) ≤
      Real.sqrt (max 0 (R - min (max L p_lo) p_hi)) -
      Real.sqrt (max 0 (L - min (max L p_lo) p_hi)) := by
  set y := min (max L p_lo) p_hi
  by_cases hpL : p ≤ L
  · have hy_le_L : y ≤ L := by
      dsimp only [y]
      by_cases h1 : p_hi ≤ L
      · exact le_trans (min_le_right _ _) h1
      · have hmax : max L p_lo = L := max_eq_left (le_trans hlo hpL)
        rw [hmax]
        exact min_le_left _ _
    have hp_le_y : p ≤ y := by
      dsimp only [y]
      exact le_min (le_trans hpL (le_max_left _ _)) hhi
    have h1 : max 0 (R - p) = R - p := max_eq_right (by linarith)
    have h2 : max 0 (L - p) = L - p := max_eq_right (by linarith)
    have h3 : max 0 (R - y) = R - y := max_eq_right (by linarith)
    have h4 : max 0 (L - y) = L - y := max_eq_right (by linarith)
    rw [h1, h2, h3, h4]
    by_cases hRL_eq : R = L
    · simp [hRL_eq]
    · have hRL_lt : L < R := lt_of_le_of_ne hLR (Ne.symm hRL_eq)
      have hsum_p_pos : 0 < Real.sqrt (R - p) + Real.sqrt (L - p) := by
        have : 0 < Real.sqrt (R - p) := Real.sqrt_pos.mpr (by linarith)
        have : 0 ≤ Real.sqrt (L - p) := Real.sqrt_nonneg _
        linarith
      have hsum_y_pos : 0 < Real.sqrt (R - y) + Real.sqrt (L - y) := by
        have : 0 < Real.sqrt (R - y) := Real.sqrt_pos.mpr (by linarith)
        have : 0 ≤ Real.sqrt (L - y) := Real.sqrt_nonneg _
        linarith
      have hsum_le : Real.sqrt (R - y) + Real.sqrt (L - y) ≤
          Real.sqrt (R - p) + Real.sqrt (L - p) :=
        add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
      have hprod_p : (Real.sqrt (R - p) - Real.sqrt (L - p)) *
          (Real.sqrt (R - p) + Real.sqrt (L - p)) = R - L := by
        have hsq1 : Real.sqrt (R - p) * Real.sqrt (R - p) = R - p := Real.mul_self_sqrt (by linarith)
        have hsq2 : Real.sqrt (L - p) * Real.sqrt (L - p) = L - p := Real.mul_self_sqrt (by linarith)
        linarith
      have hprod_y : (Real.sqrt (R - y) - Real.sqrt (L - y)) *
          (Real.sqrt (R - y) + Real.sqrt (L - y)) = R - L := by
        have hsq1 : Real.sqrt (R - y) * Real.sqrt (R - y) = R - y := Real.mul_self_sqrt (by linarith)
        have hsq2 : Real.sqrt (L - y) * Real.sqrt (L - y) = L - y := Real.mul_self_sqrt (by linarith)
        linarith
      have hnonneg : 0 ≤ Real.sqrt (R - p) - Real.sqrt (L - p) := by
        have := Real.sqrt_le_sqrt (by linarith : L - p ≤ R - p); linarith
      nlinarith
  · push Not at hpL
    have hy_ge_L : L ≤ y := by
      dsimp only [y]
      exact le_min (le_max_left _ _) (le_of_lt (lt_of_lt_of_le hpL hhi))
    have hy_le_p : y ≤ p := by
      dsimp only [y]
      exact le_trans (min_le_left _ _) (max_le (le_of_lt hpL) hlo)
    have h2 : max 0 (L - p) = 0 := max_eq_left (by linarith)
    have h4 : max 0 (L - y) = 0 := max_eq_left (by linarith)
    rw [h2, h4, Real.sqrt_zero, sub_zero, sub_zero]
    exact Real.sqrt_le_sqrt (max_le_max_left 0 (by linarith))

lemma validWit_width_bound (scale numDen left right p_lo p_hi t b G X : ℕ) (U_cap : ℝ)
    (hval : validWit scale numDen left right p_lo p_hi t b = true)
    (hnd : 0 < numDen) (hU : 0 ≤ U_cap)
    (hscale : ((10 ^ 8 : ℝ) * U_cap) ^ 2 * (G : ℝ) = ((scale : ℝ) / (numDen : ℝ)) * (X : ℝ) ^ 2) :
    U_cap *
      (Real.sqrt (max 0 (((right : ℝ) - (gridPt left p_lo p_hi : ℝ)) * (G : ℝ))) -
       Real.sqrt (max 0 (((left : ℝ) - (gridPt left p_lo p_hi : ℝ)) * (G : ℝ)))) ≤
      (((t - b : ℕ) : ℝ) * (X : ℝ)) / (10 ^ 8 : ℝ) := by
  set pt := gridPt left p_lo p_hi
  simp only [validWit, Bool.and_eq_true, Nat.ble_eq] at hval
  rcases hval with ⟨⟨hu_nat, hl_nat⟩, hbt⟩
  have hu_r : (scale : ℝ) * ((right - pt : ℕ) : ℝ) ≤ (numDen : ℝ) * ((t : ℝ) * (t : ℝ)) := by
    exact_mod_cast hu_nat
  have hl_r : (numDen : ℝ) * ((b : ℝ) * (b : ℝ)) ≤ (scale : ℝ) * ((left - pt : ℕ) : ℝ) := by
    exact_mod_cast hl_nat
  have hnd_pos : (0 : ℝ) < (numDen : ℝ) := by exact_mod_cast hnd
  have hmax_r : max 0 (((right : ℝ) - (pt : ℝ)) * (G : ℝ)) = ((right - pt : ℕ) : ℝ) * (G : ℝ) := by
    by_cases h : pt ≤ right
    · rw [Nat.cast_sub h, max_eq_right (mul_nonneg (by linarith [show (pt : ℝ) ≤ (right : ℝ) by exact_mod_cast h]) (Nat.cast_nonneg G))]
    · have h0 : right - pt = 0 := by omega
      rw [h0, Nat.cast_zero, zero_mul, max_eq_left]
      have hlt : (right : ℝ) < (pt : ℝ) := by exact_mod_cast (by omega : right < pt)
      nlinarith [Nat.cast_nonneg (α := ℝ) G]
  have hmax_l : max 0 (((left : ℝ) - (pt : ℝ)) * (G : ℝ)) = ((left - pt : ℕ) : ℝ) * (G : ℝ) := by
    by_cases h : pt ≤ left
    · rw [Nat.cast_sub h, max_eq_right (mul_nonneg (by linarith [show (pt : ℝ) ≤ (left : ℝ) by exact_mod_cast h]) (Nat.cast_nonneg G))]
    · have h0 : left - pt = 0 := by omega
      rw [h0, Nat.cast_zero, zero_mul, max_eq_left]
      have hlt : (left : ℝ) < (pt : ℝ) := by exact_mod_cast (by omega : left < pt)
      nlinarith [Nat.cast_nonneg (α := ℝ) G]
  rw [hmax_r, hmax_l]
  have htop : (10 ^ 8 : ℝ) * U_cap * Real.sqrt (((right - pt : ℕ) : ℝ) * (G : ℝ)) ≤
      (t : ℝ) * (X : ℝ) := by
    have hsq_le : ((10 ^ 8 : ℝ) * U_cap * Real.sqrt (((right - pt : ℕ) : ℝ) * (G : ℝ))) ^ 2 ≤
        ((t : ℝ) * (X : ℝ)) ^ 2 := by
      have hnonneg : 0 ≤ ((right - pt : ℕ) : ℝ) * (G : ℝ) := by positivity
      calc ((10 ^ 8 : ℝ) * U_cap * Real.sqrt (((right - pt : ℕ) : ℝ) * (G : ℝ))) ^ 2
          = ((10 ^ 8 : ℝ) * U_cap) ^ 2 * (Real.sqrt (((right - pt : ℕ) : ℝ) * (G : ℝ))) ^ 2 := by ring
        _ = ((10 ^ 8 : ℝ) * U_cap) ^ 2 * (((right - pt : ℕ) : ℝ) * (G : ℝ)) := by
            rw [Real.sq_sqrt hnonneg]
        _ = (((10 ^ 8 : ℝ) * U_cap) ^ 2 * (G : ℝ)) * ((right - pt : ℕ) : ℝ) := by ring
        _ = ((scale : ℝ) / (numDen : ℝ)) * (X : ℝ) ^ 2 * ((right - pt : ℕ) : ℝ) := by rw [hscale]
        _ = (((scale : ℝ) * ((right - pt : ℕ) : ℝ)) / (numDen : ℝ)) * (X : ℝ) ^ 2 := by ring
        _ ≤ (((numDen : ℝ) * ((t : ℝ) * (t : ℝ))) / (numDen : ℝ)) * (X : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hu_r (le_of_lt hnd_pos)) (by positivity)
        _ = ((t : ℝ) * (X : ℝ)) ^ 2 := by
            rw [mul_div_cancel_left₀ _ (ne_of_gt hnd_pos)]; ring
    nlinarith [show 0 ≤ (10 ^ 8 : ℝ) * U_cap * Real.sqrt (((right - pt : ℕ) : ℝ) * (G : ℝ)) by positivity,
      show 0 ≤ (t : ℝ) * (X : ℝ) by positivity]
  have hbot : (b : ℝ) * (X : ℝ) ≤
      (10 ^ 8 : ℝ) * U_cap * Real.sqrt (((left - pt : ℕ) : ℝ) * (G : ℝ)) := by
    have hsq_le : ((b : ℝ) * (X : ℝ)) ^ 2 ≤
        ((10 ^ 8 : ℝ) * U_cap * Real.sqrt (((left - pt : ℕ) : ℝ) * (G : ℝ))) ^ 2 := by
      have hnonneg : 0 ≤ ((left - pt : ℕ) : ℝ) * (G : ℝ) := by positivity
      calc ((b : ℝ) * (X : ℝ)) ^ 2
          = (((numDen : ℝ) * ((b : ℝ) * (b : ℝ))) / (numDen : ℝ)) * (X : ℝ) ^ 2 := by
            rw [mul_div_cancel_left₀ _ (ne_of_gt hnd_pos)]; ring
        _ ≤ (((scale : ℝ) * ((left - pt : ℕ) : ℝ)) / (numDen : ℝ)) * (X : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hl_r (le_of_lt hnd_pos)) (by positivity)
        _ = ((scale : ℝ) / (numDen : ℝ)) * (X : ℝ) ^ 2 * ((left - pt : ℕ) : ℝ) := by ring
        _ = (((10 ^ 8 : ℝ) * U_cap) ^ 2 * (G : ℝ)) * ((left - pt : ℕ) : ℝ) := by rw [← hscale]
        _ = ((10 ^ 8 : ℝ) * U_cap) ^ 2 * (((left - pt : ℕ) : ℝ) * (G : ℝ)) := by ring
        _ = ((10 ^ 8 : ℝ) * U_cap) ^ 2 * (Real.sqrt (((left - pt : ℕ) : ℝ) * (G : ℝ))) ^ 2 := by
            rw [Real.sq_sqrt hnonneg]
        _ = ((10 ^ 8 : ℝ) * U_cap * Real.sqrt (((left - pt : ℕ) : ℝ) * (G : ℝ))) ^ 2 := by ring
    nlinarith [show 0 ≤ (10 ^ 8 : ℝ) * U_cap * Real.sqrt (((left - pt : ℕ) : ℝ) * (G : ℝ)) by positivity,
      show 0 ≤ (b : ℝ) * (X : ℝ) by positivity]
  have htb : ((t - b : ℕ) : ℝ) = (t : ℝ) - (b : ℝ) := Nat.cast_sub hbt
  rw [htb]
  linarith

def bandRoots (L R tgt P : ℕ) : Finset ℕ :=
  (Finset.range R).filter (fun k => L ≤ k ^ 2 + P ∧ k ^ 2 + P < R ∧ (k ^ 2 + P) % 110 = tgt % 110)

def bandPairs (C : Finset ℕ) (L R tgt : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  C.sigma (fun P => bandRoots L R tgt P)

lemma bandRoots_card_le (left right p_lo p_hi G tgt P : ℕ)
    (hLR : left ≤ right) (hlo : p_lo * G ≤ P) (hhi : P ≤ p_hi * G) :
    ((bandRoots (left * G) (right * G) tgt P).card : ℝ) ≤
      (((Finset.range 110).filter (fun c => (c ^ 2 + P) % 110 = tgt % 110)).card : ℝ) *
        ((Real.sqrt (max 0 (((right : ℝ) - (gridPt left p_lo p_hi : ℝ)) * (G : ℝ))) -
          Real.sqrt (max 0 (((left : ℝ) - (gridPt left p_lo p_hi : ℝ)) * (G : ℝ)))) / 110 + 1) := by
  let L := left * G
  let R := right * G
  let K := bandRoots L R tgt P
  let allowedC := (Finset.range 110).filter (fun c => (c ^ 2 + P) % 110 = tgt % 110)
  have hdecomp : K.card = ∑ c ∈ allowedC, (K.filter (fun k => k % 110 = c)).card := by
    have hEq : K = allowedC.biUnion (fun c => K.filter (fun k => k % 110 = c)) := by
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, allowedC, K, bandRoots]
      constructor
      · intro hk
        refine ⟨k % 110, ⟨Nat.mod_lt _ (by decide), ?_⟩, hk, rfl⟩
        have hsq : (k % 110) ^ 2 % 110 = k ^ 2 % 110 := by simp [sq, Nat.mul_mod]
        have : ((k % 110) ^ 2 + P) % 110 = (k ^ 2 + P) % 110 := by
          rw [Nat.add_mod, hsq, ← Nat.add_mod]
        rw [this]
        exact hk.2.2.2
      · rintro ⟨c, _, hk, _⟩; exact hk
    conv_lhs => rw [hEq]
    rw [Finset.card_biUnion]
    intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [Finset.mem_filter] at hk₁ hk₂
    exact hne (hk₁.2.symm.trans hk₂.2)
  let W := Real.sqrt (max 0 (((right : ℝ) - (gridPt left p_lo p_hi : ℝ)) * (G : ℝ))) -
    Real.sqrt (max 0 (((left : ℝ) - (gridPt left p_lo p_hi : ℝ)) * (G : ℝ)))
  have hW0 : 0 ≤ W := by
    dsimp only [W]
    have hLR_r : (left : ℝ) ≤ (right : ℝ) := by exact_mod_cast hLR
    have hG0 : (0 : ℝ) ≤ (G : ℝ) := Nat.cast_nonneg G
    have hle : max 0 (((left : ℝ) - (gridPt left p_lo p_hi : ℝ)) * (G : ℝ)) ≤
        max 0 (((right : ℝ) - (gridPt left p_lo p_hi : ℝ)) * (G : ℝ)) :=
      max_le_max_left 0 (by nlinarith)
    linarith [Real.sqrt_le_sqrt hle]
  have hspan : ∀ k₁ ∈ K, ∀ k₂ ∈ K, k₁ ≤ k₂ → (k₂ : ℝ) - (k₁ : ℝ) ≤ W := by
    intro k₁ hk₁ k₂ hk₂ _
    simp only [K, bandRoots, Finset.mem_filter] at hk₁ hk₂
    have hk₁_ge : Real.sqrt (max 0 ((L : ℝ) - (P : ℝ))) ≤ (k₁ : ℝ) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨Nat.cast_nonneg k₁, ?_⟩
      apply max_le (by positivity)
      have h1 : (L : ℝ) ≤ (k₁ : ℝ) ^ 2 + (P : ℝ) := by exact_mod_cast hk₁.2.1
      linarith
    have hk₂_le : (k₂ : ℝ) ≤ Real.sqrt (max 0 ((R : ℝ) - (P : ℝ))) := by
      apply Real.le_sqrt_of_sq_le
      apply le_max_of_le_right
      have h2 : (k₂ : ℝ) ^ 2 + (P : ℝ) ≤ (R : ℝ) := by
        exact_mod_cast le_of_lt hk₂.2.2.1
      linarith
    have hmono := sqrt_diff_le_at_gridPt (L : ℝ) (R : ℝ) ((p_lo * G : ℕ) : ℝ) ((p_hi * G : ℕ) : ℝ)
      (P : ℝ) (by exact_mod_cast Nat.mul_le_mul_right G hLR) (by exact_mod_cast hlo) (by exact_mod_cast hhi)
    have hy_eq : min (max (L : ℝ) ((p_lo * G : ℕ) : ℝ)) ((p_hi * G : ℕ) : ℝ) =
        (gridPt left p_lo p_hi : ℝ) * (G : ℝ) := by
      have hnat : min (max (left * G) (p_lo * G)) (p_hi * G) = gridPt left p_lo p_hi * G := by
        dsimp only [gridPt]
        have hmax : max (left * G) (p_lo * G) = max left p_lo * G := by
          rcases le_total left p_lo with h | h
          · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_right G h)]
          · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_right G h)]
        rw [hmax]
        rcases le_total (max left p_lo) p_hi with h | h
        · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_right G h)]
        · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_right G h)]
      have hcast : ((min (max (left * G) (p_lo * G)) (p_hi * G) : ℕ) : ℝ) =
          (gridPt left p_lo p_hi : ℝ) * (G : ℝ) := by exact_mod_cast hnat
      rw [← hcast]
      simp only [L, Nat.cast_min, Nat.cast_max, Nat.cast_mul]
    have hR_eq : (R : ℝ) - (gridPt left p_lo p_hi : ℝ) * (G : ℝ) =
        ((right : ℝ) - (gridPt left p_lo p_hi : ℝ)) * (G : ℝ) := by
      simp only [R, Nat.cast_mul]; ring
    have hL_eq : (L : ℝ) - (gridPt left p_lo p_hi : ℝ) * (G : ℝ) =
        ((left : ℝ) - (gridPt left p_lo p_hi : ℝ)) * (G : ℝ) := by
      simp only [L, Nat.cast_mul]; ring
    rw [hy_eq, hR_eq, hL_eq] at hmono
    dsimp only [W]
    linarith
  have hcast : (K.card : ℝ) = ∑ c ∈ allowedC, ((K.filter (fun k => k % 110 = c)).card : ℝ) := by
    rw [hdecomp]; push_cast; rfl
  rw [hcast]
  calc ∑ c ∈ allowedC, ((K.filter (fun k => k % 110 = c)).card : ℝ)
      ≤ ∑ _c ∈ allowedC, (W / 110 + 1) := by
        refine Finset.sum_le_sum fun c hc => ?_
        exact card_roots_mod110_real_le K c (Finset.mem_range.mp (Finset.mem_filter.mp hc).1) W hW0 hspan
    _ = (allowedC.card : ℝ) * (W / 110 + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]

lemma bandPairs_even_le (C : Finset ℕ) (s scale numDen left right p_lo p_hi t b G X tgt : ℕ) (U_cap : ℝ)
    (hLR : left ≤ right)
    (hval : validWit scale numDen left right p_lo p_hi t b = true)
    (hnd : 0 < numDen) (hU : 0 ≤ U_cap) (hC_le : (C.card : ℝ) ≤ U_cap)
    (hscale : ((10 ^ 8 : ℝ) * U_cap) ^ 2 * (G : ℝ) = ((scale : ℝ) / (numDen : ℝ)) * (X : ℝ) ^ 2)
    (hmem : ∀ P ∈ C, P % 10 = s ∧ 11 ∣ P ∧ p_lo * G ≤ P ∧ P ≤ p_hi * G) :
    ((bandPairs C (left * G) (right * G) tgt).card : ℝ) ≤
      (c10 tgt s * c11Even tgt : ℝ) * ((((t - b : ℕ) : ℝ) * (X : ℝ)) / (110 * (10 ^ 8 : ℝ))) +
      (c10 tgt s * c11Even tgt : ℝ) * (C.card : ℝ) := by
  let W := Real.sqrt (max 0 (((right : ℝ) - (gridPt left p_lo p_hi : ℝ)) * (G : ℝ))) -
    Real.sqrt (max 0 (((left : ℝ) - (gridPt left p_lo p_hi : ℝ)) * (G : ℝ)))
  have hW0 : 0 ≤ W := by
    dsimp only [W]
    have hLR_r : (left : ℝ) ≤ (right : ℝ) := by exact_mod_cast hLR
    have hG0 : (0 : ℝ) ≤ (G : ℝ) := Nat.cast_nonneg G
    linarith [Real.sqrt_le_sqrt (max_le_max_left 0 (by nlinarith : ((left : ℝ) - (gridPt left p_lo p_hi : ℝ)) * (G : ℝ) ≤ ((right : ℝ) - (gridPt left p_lo p_hi : ℝ)) * (G : ℝ)))]
  have hUW := validWit_width_bound scale numDen left right p_lo p_hi t b G X U_cap hval hnd hU hscale
  rw [bandPairs, Finset.card_sigma, Nat.cast_sum]
  calc ∑ P ∈ C, ((bandRoots (left * G) (right * G) tgt P).card : ℝ)
      ≤ ∑ P ∈ C, (((Finset.range 110).filter (fun c => (c ^ 2 + P) % 110 = tgt % 110)).card : ℝ) * (W / 110 + 1) := by
        refine Finset.sum_le_sum fun P hP => ?_
        have ⟨_, _, hlo, hhi⟩ := hmem P hP
        exact bandRoots_card_le left right p_lo p_hi G tgt P hLR hlo hhi
    _ = ∑ _P ∈ C, ((c10 tgt s * c11Even tgt : ℝ) * (W / 110 + 1)) := by
        refine Finset.sum_congr rfl fun P hP => ?_
        have ⟨hsP, hdvd, _, _⟩ := hmem P hP
        rw [card_mod110_rootClasses, hsP, Nat.dvd_iff_mod_eq_zero.mp hdvd, ← c11Even_eq_c11_zero]
        push_cast; rfl
    _ = (C.card : ℝ) * ((c10 tgt s * c11Even tgt : ℝ) * (W / 110 + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (c10 tgt s * c11Even tgt : ℝ) * ((C.card : ℝ) * W / 110) +
        (c10 tgt s * c11Even tgt : ℝ) * (C.card : ℝ) := by ring
    _ ≤ (c10 tgt s * c11Even tgt : ℝ) * ((U_cap * W) / 110) +
        (c10 tgt s * c11Even tgt : ℝ) * (C.card : ℝ) := by
        have hc0 : (0 : ℝ) ≤ (c10 tgt s * c11Even tgt : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hC_le hW0]
    _ ≤ (c10 tgt s * c11Even tgt : ℝ) * ((((t - b : ℕ) : ℝ) * (X : ℝ)) / (110 * (10 ^ 8 : ℝ))) +
        (c10 tgt s * c11Even tgt : ℝ) * (C.card : ℝ) := by
        have hc0 : (0 : ℝ) ≤ (c10 tgt s * c11Even tgt : ℝ) := by positivity
        have hdiv : (U_cap * W) / 110 ≤ (((t - b : ℕ) : ℝ) * (X : ℝ)) / (110 * (10 ^ 8 : ℝ)) := by
          have : (U_cap * W) / 110 ≤ ((((t - b : ℕ) : ℝ) * (X : ℝ)) / (10 ^ 8 : ℝ)) / 110 := by
            linarith
          linarith
        nlinarith

lemma sum_c11_le_of_dev (C : Finset ℕ) (tgt E_C : ℕ)
    (hdev : ∀ r < 11, 11 * (C.filter (fun P => P % 11 = r)).card ≤ C.card + E_C) :
    ∑ P ∈ C, c11 tgt (P % 11) ≤ C.card + E_C := by
  have hgroup : ∑ P ∈ C, c11 tgt (P % 11) =
      ∑ r ∈ Finset.range 11, (C.filter (fun P => P % 11 = r)).card * c11 tgt r := by
    have hsplit : C = (Finset.range 11).biUnion (fun r => C.filter (fun P => P % 11 = r)) := by
      ext P
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun hP => ⟨P % 11, Nat.mod_lt _ (by decide), hP, rfl⟩, fun ⟨_, _, hP, _⟩ => hP⟩
    conv_lhs => rw [hsplit]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      calc ∑ P ∈ C.filter (fun P => P % 11 = r), c11 tgt (P % 11)
          = ∑ _P ∈ C.filter (fun P => P % 11 = r), c11 tgt r :=
            Finset.sum_congr rfl fun P hP => by rw [(Finset.mem_filter.mp hP).2]
        _ = (C.filter (fun P => P % 11 = r)).card * c11 tgt r := by
            rw [Finset.sum_const, smul_eq_mul]
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro P h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have h11 : 11 * ∑ P ∈ C, c11 tgt (P % 11) ≤ 11 * (C.card + E_C) := by
    rw [hgroup, Finset.mul_sum]
    calc ∑ r ∈ Finset.range 11, 11 * ((C.filter (fun P => P % 11 = r)).card * c11 tgt r)
        = ∑ r ∈ Finset.range 11, (11 * (C.filter (fun P => P % 11 = r)).card) * c11 tgt r := by
          refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ ∑ r ∈ Finset.range 11, (C.card + E_C) * c11 tgt r := by
          refine Finset.sum_le_sum fun r hr =>
            Nat.mul_le_mul_right _ (hdev r (Finset.mem_range.mp hr))
      _ = (C.card + E_C) * ∑ r ∈ Finset.range 11, c11 tgt r := by rw [← Finset.mul_sum]
      _ = (C.card + E_C) * 11 := by rw [sum_c11_eq_11]
      _ = 11 * (C.card + E_C) := by ring
  omega

lemma bandPairs_odd_le (C : Finset ℕ) (s scale numDen left right p_lo p_hi t b G X tgt E_C sq_hi : ℕ) (U_cap : ℝ)
    (hLR : left ≤ right)
    (hval : validWit scale numDen left right p_lo p_hi t b = true)
    (hnd : 0 < numDen) (hU : 0 ≤ U_cap) (hC_le : (C.card : ℝ) ≤ U_cap)
    (hsq : right * G ≤ sq_hi ^ 2)
    (hscale : ((10 ^ 8 : ℝ) * U_cap) ^ 2 * (G : ℝ) = ((scale : ℝ) / (numDen : ℝ)) * (X : ℝ) ^ 2)
    (hdev : ∀ r < 11, 11 * (C.filter (fun P => P % 11 = r)).card ≤ C.card + E_C)
    (hmem : ∀ P ∈ C, P % 10 = s ∧ p_lo * G ≤ P ∧ P ≤ p_hi * G) :
    ((bandPairs C (left * G) (right * G) tgt).card : ℝ) ≤
      (c10 tgt s : ℝ) * ((((t - b : ℕ) : ℝ) * (X : ℝ)) / (110 * (10 ^ 8 : ℝ))) +
      (c10 tgt s : ℝ) * (C.card : ℝ) +
      (c10 tgt s : ℝ) * (E_C : ℝ) * ((sq_hi : ℝ) / 110 + 1) := by
  let W := Real.sqrt (max 0 (((right : ℝ) - (gridPt left p_lo p_hi : ℝ)) * (G : ℝ))) -
    Real.sqrt (max 0 (((left : ℝ) - (gridPt left p_lo p_hi : ℝ)) * (G : ℝ)))
  have hW0 : 0 ≤ W := by
    dsimp only [W]
    have hLR_r : (left : ℝ) ≤ (right : ℝ) := by exact_mod_cast hLR
    have hG0 : (0 : ℝ) ≤ (G : ℝ) := Nat.cast_nonneg G
    linarith [Real.sqrt_le_sqrt (max_le_max_left 0 (by nlinarith : ((left : ℝ) - (gridPt left p_lo p_hi : ℝ)) * (G : ℝ) ≤ ((right : ℝ) - (gridPt left p_lo p_hi : ℝ)) * (G : ℝ)))]
  have hW_le_sq : W ≤ (sq_hi : ℝ) := by
    dsimp only [W]
    have h1 : Real.sqrt (max 0 (((right : ℝ) - (gridPt left p_lo p_hi : ℝ)) * (G : ℝ))) ≤ (sq_hi : ℝ) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨Nat.cast_nonneg sq_hi, max_le (by positivity) ?_⟩
      have hsq_r : (right : ℝ) * (G : ℝ) ≤ (sq_hi : ℝ) ^ 2 := by exact_mod_cast hsq
      have hpt0 : (0 : ℝ) ≤ (gridPt left p_lo p_hi : ℝ) * (G : ℝ) := by positivity
      linarith
    have h2 : 0 ≤ Real.sqrt (max 0 (((left : ℝ) - (gridPt left p_lo p_hi : ℝ)) * (G : ℝ))) :=
      Real.sqrt_nonneg _
    linarith
  have hUW := validWit_width_bound scale numDen left right p_lo p_hi t b G X U_cap hval hnd hU hscale
  have hsum_c11 : (∑ P ∈ C, (c11 tgt (P % 11) : ℝ)) ≤ (C.card : ℝ) + (E_C : ℝ) := by
    exact_mod_cast sum_c11_le_of_dev C tgt E_C hdev
  rw [bandPairs, Finset.card_sigma, Nat.cast_sum]
  calc ∑ P ∈ C, ((bandRoots (left * G) (right * G) tgt P).card : ℝ)
      ≤ ∑ P ∈ C, (((Finset.range 110).filter (fun c => (c ^ 2 + P) % 110 = tgt % 110)).card : ℝ) * (W / 110 + 1) := by
        refine Finset.sum_le_sum fun P hP => ?_
        have ⟨_, hlo, hhi⟩ := hmem P hP
        exact bandRoots_card_le left right p_lo p_hi G tgt P hLR hlo hhi
    _ = ∑ P ∈ C, ((c10 tgt s : ℝ) * (c11 tgt (P % 11) : ℝ) * (W / 110 + 1)) := by
        refine Finset.sum_congr rfl fun P hP => ?_
        have ⟨hsP, _, _⟩ := hmem P hP
        rw [card_mod110_rootClasses, hsP]
        push_cast; rfl
    _ = (c10 tgt s : ℝ) * (∑ P ∈ C, (c11 tgt (P % 11) : ℝ)) * (W / 110 + 1) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (c10 tgt s : ℝ) * ((C.card : ℝ) + (E_C : ℝ)) * (W / 110 + 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_c11 (Nat.cast_nonneg _))
          (by linarith)
    _ = (c10 tgt s : ℝ) * ((C.card : ℝ) * W / 110) +
        (c10 tgt s : ℝ) * (C.card : ℝ) +
        (c10 tgt s : ℝ) * (E_C : ℝ) * (W / 110 + 1) := by ring
    _ ≤ (c10 tgt s : ℝ) * ((((t - b : ℕ) : ℝ) * (X : ℝ)) / (110 * (10 ^ 8 : ℝ))) +
        (c10 tgt s : ℝ) * (C.card : ℝ) +
        (c10 tgt s : ℝ) * (E_C : ℝ) * ((sq_hi : ℝ) / 110 + 1) := by
        have h1 : (C.card : ℝ) * W / 110 ≤ (((t - b : ℕ) : ℝ) * (X : ℝ)) / (110 * (10 ^ 8 : ℝ)) := by
          have : (C.card : ℝ) * W ≤ U_cap * W := mul_le_mul_of_nonneg_right hC_le hW0
          linarith
        have h2 : (c10 tgt s : ℝ) * ((C.card : ℝ) * W / 110) ≤
            (c10 tgt s : ℝ) * ((((t - b : ℕ) : ℝ) * (X : ℝ)) / (110 * (10 ^ 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        have h3 : (c10 tgt s : ℝ) * (E_C : ℝ) * (W / 110 + 1) ≤
            (c10 tgt s : ℝ) * (E_C : ℝ) * ((sq_hi : ℝ) / 110 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith

/-! ### Part C: Palindrome prefix classes, digit bounds, and counts -/

/-- Even-length palindromes of length `2m` (`m ≥ 2`) with 2-digit prefix `a`. -/
noncomputable def evenPrefix2Pals (m a : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun P => IsPal P ∧ P / 10 ^ (2 * m - 2) = a) (Classical.decPred _)
    (Finset.Ico (10 ^ (2 * m - 1)) (10 ^ (2 * m)))

/-- Even-length palindromes of length `2m` (`m ≥ 1`) with leading (= units) digit `s`. -/
noncomputable def evenLead1Pals (m s : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun P => IsPal P ∧ P % 10 = s) (Classical.decPred _)
    (Finset.Ico (10 ^ (2 * m - 1)) (10 ^ (2 * m)))

/-- Even-length palindromes of length `2, 4, ..., 2 * M_e` with leading digit `s`. -/
noncomputable def evenRemPals (M_e s : ℕ) : Finset ℕ :=
  (Finset.range M_e).biUnion (fun k => evenLead1Pals (k + 1) s)

/-- Odd-length palindromes of length `1, 3, ..., 2 * M_o - 1` with leading digit `s`. -/
noncomputable def oddRemPals (M_o s : ℕ) : Finset ℕ :=
  (Finset.range M_o).biUnion (fun j => oddLeadPals j {s})

lemma pal_digits_length_of_Ico (L P : ℕ) (hL : 1 ≤ L)
    (hlo : 10 ^ (L - 1) ≤ P) (hhi : P < 10 ^ L) :
    (Nat.digits 10 P).length = L := by
  have h1 := (Nat.digits_length_le_iff (by decide : 1 < 10) P).mpr hhi
  have h2 := (Nat.lt_digits_length_iff (by decide : 1 < 10) P).mpr hlo
  omega

lemma pal_mod10_eq_top_digit (L P : ℕ) (hL : 1 ≤ L)
    (hlo : 10 ^ (L - 1) ≤ P) (hhi : P < 10 ^ L) (hpal : IsPal P) :
    P / 10 ^ (L - 1) = P % 10 := by
  have hlen := pal_digits_length_of_Ico L P hL hlo hhi
  have hPpos : 0 < P := lt_of_lt_of_le (by positivity) hlo
  have hDrev : (Nat.digits 10 P).reverse = Nat.digits 10 P := List.Palindrome.reverse_eq hpal
  have h0 : (Nat.digits 10 P)[0]'(by omega) = P % 10 := by
    have := Nat.digits_def' (by decide : 1 < 10) hPpos
    simp [this]
  have hlast : (Nat.digits 10 P)[L - 1]'(by omega) = P % 10 := by
    have hrev0 : (Nat.digits 10 P).reverse[0]'(by rw [List.length_reverse]; omega) =
        (Nat.digits 10 P)[0]'(by omega) := by simp [hDrev]
    rw [List.getElem_reverse] at hrev0
    have hidx : (Nat.digits 10 P).length - 1 - 0 = L - 1 := by omega
    have h1 : (Nat.digits 10 P)[L - 1]'(by omega) = (Nat.digits 10 P)[0]'(by omega) := by
      convert hrev0 using 2
      exact hidx.symm
    exact h1.trans h0
  let init := (Nat.digits 10 P).take (L - 1)
  have hinit_len : init.length = L - 1 := by dsimp only [init]; rw [List.length_take, hlen]; omega
  have hD_split : init ++ [P % 10] = Nat.digits 10 P := by
    apply List.ext_getElem
    · rw [List.length_append, List.length_singleton, hinit_len, hlen]; omega
    · intro i hi1 hi2
      by_cases hij : i < L - 1
      · rw [List.getElem_append_left (by omega)]
        simp [init, List.getElem_take]
      · have hi_eq : i = L - 1 := by omega
        subst hi_eq
        rw [List.getElem_append_right (by omega)]
        simp [hinit_len, hlast]
  have hP_eq : P = Nat.ofDigits 10 init + 10 ^ (L - 1) * (P % 10) := by
    conv_lhs => rw [← Nat.ofDigits_digits 10 P, ← hD_split, Nat.ofDigits_append]
    simp [Nat.ofDigits_cons, hinit_len]
  have hinit_lt : Nat.ofDigits 10 init < 10 ^ (L - 1) := by
    rw [← hinit_len]
    exact ofDigits_lt_pow init (fun d hd => Nat.digits_lt_base (by decide) (List.mem_of_mem_take hd))
  have hpow_pos : 0 < 10 ^ (L - 1) := by positivity
  conv_lhs => rw [hP_eq]
  rw [Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hinit_lt, zero_add]

lemma pal_top2_digits (L P : ℕ) (hL : 2 ≤ L)
    (hlo : 10 ^ (L - 1) ≤ P) (hhi : P < 10 ^ L) (hpal : IsPal P) :
    (Nat.digits 10 P)[0]'(by have := pal_digits_length_of_Ico L P (by omega) hlo hhi; omega) =
      (P / 10 ^ (L - 2)) / 10 ∧
    (Nat.digits 10 P)[1]'(by have := pal_digits_length_of_Ico L P (by omega) hlo hhi; omega) =
      (P / 10 ^ (L - 2)) % 10 := by
  have hlen := pal_digits_length_of_Ico L P (by omega) hlo hhi
  have hDrev : (Nat.digits 10 P).reverse = Nat.digits 10 P := List.Palindrome.reverse_eq hpal
  have hlast0 : (Nat.digits 10 P)[L - 1]'(by omega) = (Nat.digits 10 P)[0]'(by omega) := by
    have hrev0 : (Nat.digits 10 P).reverse[0]'(by rw [List.length_reverse]; omega) =
        (Nat.digits 10 P)[0]'(by omega) := by simp [hDrev]
    rw [List.getElem_reverse] at hrev0
    convert hrev0 using 2
    omega
  have hlast1 : (Nat.digits 10 P)[L - 2]'(by omega) = (Nat.digits 10 P)[1]'(by omega) := by
    have hrev1 : (Nat.digits 10 P).reverse[1]'(by rw [List.length_reverse]; omega) =
        (Nat.digits 10 P)[1]'(by omega) := by simp [hDrev]
    rw [List.getElem_reverse] at hrev1
    convert hrev1 using 2
    omega
  let init := (Nat.digits 10 P).take (L - 2)
  have hinit_len : init.length = L - 2 := by dsimp only [init]; rw [List.length_take, hlen]; omega
  let d0 := (Nat.digits 10 P)[0]'(by omega)
  let d1 := (Nat.digits 10 P)[1]'(by omega)
  have hD_split : init ++ [d1, d0] = Nat.digits 10 P := by
    apply List.ext_getElem
    · rw [List.length_append, List.length_cons, List.length_singleton, hinit_len, hlen]; omega
    · intro i hi1 hi2
      by_cases hi : i < L - 2
      · rw [List.getElem_append_left (by omega)]
        simp [init, List.getElem_take]
      · by_cases hi' : i = L - 2
        · subst hi'
          rw [List.getElem_append_right (by omega)]
          simp [hinit_len, d1, hlast1]
        · have hi'' : i = L - 1 := by omega
          subst hi''
          rw [List.getElem_append_right (by omega)]
          have hsub : L - 1 - init.length = 1 := by omega
          simp [hsub, d0, hlast0]
  have hP_eq : P = Nat.ofDigits 10 init + 10 ^ (L - 2) * (d1 + 10 * d0) := by
    conv_lhs => rw [← Nat.ofDigits_digits 10 P, ← hD_split, Nat.ofDigits_append]
    simp [Nat.ofDigits_cons, hinit_len]
  have hinit_lt : Nat.ofDigits 10 init < 10 ^ (L - 2) := by
    rw [← hinit_len]
    exact ofDigits_lt_pow init (fun d hd => Nat.digits_lt_base (by decide) (List.mem_of_mem_take hd))
  have hdiv : P / 10 ^ (L - 2) = d1 + 10 * d0 := by
    have hpow_pos : 0 < 10 ^ (L - 2) := by positivity
    rw [hP_eq, Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hinit_lt, zero_add]
  have hd1_lt : d1 < 10 := Nat.digits_lt_base (by decide) (List.getElem_mem (by omega))
  rw [hdiv]
  exact ⟨by omega, by omega⟩

lemma evenPal_eq_take_append_reverse (m P : ℕ) (hm : 1 ≤ m)
    (hlo : 10 ^ (2 * m - 1) ≤ P) (hhi : P < 10 ^ (2 * m)) (hpal : IsPal P) :
    Nat.digits 10 P = (Nat.digits 10 P).take m ++ ((Nat.digits 10 P).take m).reverse := by
  have hlen := pal_digits_length_of_Ico (2 * m) P (by omega) hlo hhi
  have hrev : (Nat.digits 10 P).reverse = Nat.digits 10 P := List.Palindrome.reverse_eq hpal
  apply List.ext_getElem
  · rw [List.length_append, List.length_reverse, List.length_take, hlen]; omega
  · intro i hi1 hi2
    have htake_len : ((Nat.digits 10 P).take m).length = m := by rw [List.length_take, hlen]; omega
    by_cases him : i < m
    · rw [List.getElem_append_left (by omega), List.getElem_take]
    · rw [List.getElem_append_right (by omega), List.getElem_reverse, List.getElem_take]
      have hrev_i : (Nat.digits 10 P).reverse[2 * m - 1 - i]'(by rw [List.length_reverse]; omega) =
          (Nat.digits 10 P)[2 * m - 1 - i]'(by omega) := by simp [hrev]
      rw [List.getElem_reverse] at hrev_i
      have h1 : (Nat.digits 10 P)[i]'hi1 =
          (Nat.digits 10 P)[(Nat.digits 10 P).length - 1 - (2 * m - 1 - i)]'(by omega) := by
        convert rfl using 2; omega
      have h2 : (Nat.digits 10 P)[2 * m - 1 - i]'(by omega) =
          (Nat.digits 10 P)[((Nat.digits 10 P).take m).length - 1 - (i - ((Nat.digits 10 P).take m).length)]'(by omega) := by
        convert rfl using 2; omega
      exact (h1.trans hrev_i).trans h2

lemma card_evenPrefix2Pals_le (m a : ℕ) (hm : 2 ≤ m) :
    (evenPrefix2Pals m a).card ≤ 10 ^ (m - 2) := by
  rw [← card_digitTuples (m - 2)]
  refine Finset.card_le_card_of_injOn (fun P => ((Nat.digits 10 P).take m).drop 2) ?_ ?_
  · intro P hP
    have hP' := Finset.mem_coe.mp hP
    simp only [evenPrefix2Pals, Finset.mem_filter, Finset.mem_Ico] at hP'
    have hlen := pal_digits_length_of_Ico (2 * m) P (by omega) hP'.1.1 hP'.1.2
    rw [Finset.mem_coe, mem_digitTuples]
    refine ⟨by rw [List.length_drop, List.length_take, hlen]; omega, ?_⟩
    intro d hd
    exact Nat.digits_lt_base (by decide) (List.mem_of_mem_take (List.mem_of_mem_drop hd))
  · intro P₁ h₁ P₂ h₂ heq
    have h₁' := Finset.mem_coe.mp h₁
    have h₂' := Finset.mem_coe.mp h₂
    simp only [evenPrefix2Pals, Finset.mem_filter, Finset.mem_Ico] at h₁' h₂'
    have hlen₁ := pal_digits_length_of_Ico (2 * m) P₁ (by omega) h₁'.1.1 h₁'.1.2
    have hlen₂ := pal_digits_length_of_Ico (2 * m) P₂ (by omega) h₂'.1.1 h₂'.1.2
    have ⟨h10, h11⟩ := pal_top2_digits (2 * m) P₁ (by omega) h₁'.1.1 h₁'.1.2 h₁'.2.1
    have ⟨h20, h21⟩ := pal_top2_digits (2 * m) P₂ (by omega) h₂'.1.1 h₂'.1.2 h₂'.2.1
    have h10' : (Nat.digits 10 P₁)[0]'(by omega) = a / 10 := h10.trans (congrArg (· / 10) h₁'.2.2)
    have h11' : (Nat.digits 10 P₁)[1]'(by omega) = a % 10 := h11.trans (congrArg (· % 10) h₁'.2.2)
    have h20' : (Nat.digits 10 P₂)[0]'(by omega) = a / 10 := h20.trans (congrArg (· / 10) h₂'.2.2)
    have h21' : (Nat.digits 10 P₂)[1]'(by omega) = a % 10 := h21.trans (congrArg (· % 10) h₂'.2.2)
    have htake_eq : (Nat.digits 10 P₁).take m = (Nat.digits 10 P₂).take m := by
      apply List.ext_getElem
      · rw [List.length_take, List.length_take, hlen₁, hlen₂]
      · intro i hi1 hi2
        have him : i < m := by rw [List.length_take, hlen₁] at hi1; omega
        rw [List.getElem_take, List.getElem_take]
        match i with
        | 0 => exact h10'.trans h20'.symm
        | 1 => exact h11'.trans h21'.symm
        | k + 2 =>
          have hget := congrArg (fun L => L[k]?) heq
          have hk1 : k < (((Nat.digits 10 P₁).take m).drop 2).length := by
            rw [List.length_drop, List.length_take, hlen₁]; omega
          have hk2 : k < (((Nat.digits 10 P₂).take m).drop 2).length := by
            rw [List.length_drop, List.length_take, hlen₂]; omega
          rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2, Option.some.injEq] at hget
          simp only [List.getElem_drop, List.getElem_take] at hget
          have hcomm : 2 + k = k + 2 := Nat.add_comm 2 k
          simp only [hcomm] at hget
          exact hget
    have hdig_eq : Nat.digits 10 P₁ = Nat.digits 10 P₂ := by
      rw [evenPal_eq_take_append_reverse m P₁ (by omega) h₁'.1.1 h₁'.1.2 h₁'.2.1,
        evenPal_eq_take_append_reverse m P₂ (by omega) h₂'.1.1 h₂'.1.2 h₂'.2.1, htake_eq]
    rw [← Nat.ofDigits_digits 10 P₁, ← Nat.ofDigits_digits 10 P₂, hdig_eq]

lemma card_evenLead1Pals_le (m s : ℕ) (hm : 1 ≤ m) :
    (evenLead1Pals m s).card ≤ 10 ^ (m - 1) := by
  rw [← card_digitTuples (m - 1)]
  refine Finset.card_le_card_of_injOn (fun P => ((Nat.digits 10 P).take m).drop 1) ?_ ?_
  · intro P hP
    have hP' := Finset.mem_coe.mp hP
    simp only [evenLead1Pals, Finset.mem_filter, Finset.mem_Ico] at hP'
    have hlen := pal_digits_length_of_Ico (2 * m) P (by omega) hP'.1.1 hP'.1.2
    rw [Finset.mem_coe, mem_digitTuples]
    refine ⟨by rw [List.length_drop, List.length_take, hlen]; omega, ?_⟩
    intro d hd
    exact Nat.digits_lt_base (by decide) (List.mem_of_mem_take (List.mem_of_mem_drop hd))
  · intro P₁ h₁ P₂ h₂ heq
    have h₁' := Finset.mem_coe.mp h₁
    have h₂' := Finset.mem_coe.mp h₂
    simp only [evenLead1Pals, Finset.mem_filter, Finset.mem_Ico] at h₁' h₂'
    have hlen₁ := pal_digits_length_of_Ico (2 * m) P₁ (by omega) h₁'.1.1 h₁'.1.2
    have hlen₂ := pal_digits_length_of_Ico (2 * m) P₂ (by omega) h₂'.1.1 h₂'.1.2
    have hP₁pos : 0 < P₁ := lt_of_lt_of_le (by positivity) h₁'.1.1
    have hP₂pos : 0 < P₂ := lt_of_lt_of_le (by positivity) h₂'.1.1
    have h10 : (Nat.digits 10 P₁)[0]'(by omega) = s := by
      have := Nat.digits_def' (by decide : 1 < 10) hP₁pos
      simp [this, h₁'.2.2]
    have h20 : (Nat.digits 10 P₂)[0]'(by omega) = s := by
      have := Nat.digits_def' (by decide : 1 < 10) hP₂pos
      simp [this, h₂'.2.2]
    have htake_eq : (Nat.digits 10 P₁).take m = (Nat.digits 10 P₂).take m := by
      apply List.ext_getElem
      · rw [List.length_take, List.length_take, hlen₁, hlen₂]
      · intro i hi1 hi2
        have him : i < m := by rw [List.length_take, hlen₁] at hi1; omega
        rw [List.getElem_take, List.getElem_take]
        match i with
        | 0 => exact h10.trans h20.symm
        | k + 1 =>
          have hget := congrArg (fun L => L[k]?) heq
          have hk1 : k < (((Nat.digits 10 P₁).take m).drop 1).length := by
            rw [List.length_drop, List.length_take, hlen₁]; omega
          have hk2 : k < (((Nat.digits 10 P₂).take m).drop 1).length := by
            rw [List.length_drop, List.length_take, hlen₂]; omega
          rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2, Option.some.injEq] at hget
          simp only [List.getElem_drop, List.getElem_take] at hget
          have hcomm : 1 + k = k + 1 := Nat.add_comm 1 k
          simp only [hcomm] at hget
          exact hget
    have hdig_eq : Nat.digits 10 P₁ = Nat.digits 10 P₂ := by
      rw [evenPal_eq_take_append_reverse m P₁ hm h₁'.1.1 h₁'.1.2 h₁'.2.1,
        evenPal_eq_take_append_reverse m P₂ hm h₂'.1.1 h₂'.1.2 h₂'.2.1, htake_eq]
    rw [← Nat.ofDigits_digits 10 P₁, ← Nat.ofDigits_digits 10 P₂, hdig_eq]

lemma geom_ten_sum (M : ℕ) : 9 * ∑ k ∈ Finset.range M, 10 ^ k + 1 = 10 ^ M := by
  induction M with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    omega

lemma card_evenRemPals_le (M s : ℕ) : 9 * (evenRemPals M s).card ≤ 10 ^ M := by
  have hle : (evenRemPals M s).card ≤ ∑ k ∈ Finset.range M, (evenLead1Pals (k + 1) s).card :=
    Finset.card_biUnion_le
  have hsum : ∑ k ∈ Finset.range M, (evenLead1Pals (k + 1) s).card ≤ ∑ k ∈ Finset.range M, 10 ^ k := by
    refine Finset.sum_le_sum fun k _ => ?_
    simpa using card_evenLead1Pals_le (k + 1) s (by omega)
  have hg := geom_ten_sum M
  omega

lemma oddLeadPals_singleton_card (j s : ℕ) (hs1 : 1 ≤ s) (hs9 : s ≤ 9) :
    (oddLeadPals j {s}).card = 10 ^ j := by
  cases j with
  | zero =>
    have hEq : oddLeadPals 0 {s} = {s} := by
      classical
      ext P
      simp only [oddLeadPals, Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton,
        mul_zero, pow_zero, zero_add, pow_one]
      constructor
      · rintro ⟨⟨h1, h2⟩, -, hmod⟩; omega
      · intro hP
        rw [hP]
        refine ⟨⟨hs1, by omega⟩, ?_, by omega⟩
        rw [IsPal, List.Palindrome.iff_reverse_eq, Nat.digits_of_lt 10 s (by omega) (by omega)]
        rfl
    rw [hEq]; simp
  | succ k =>
    have h := (lemma2_1_block (k + 1) {s} (by omega) (Finset.singleton_nonempty s)
      (by intro x hx; rw [Finset.mem_singleton] at hx; subst hx; exact Finset.mem_Icc.mpr ⟨hs1, hs9⟩)).1
    simpa using h

lemma oddLeadPals_singleton_dev (j s r : ℕ) (hs1 : 1 ≤ s) (hs9 : s ≤ 9) (hr : r < 11) :
    11 * ((oddLeadPals j {s}).filter (fun P => P % 11 = r)).card ≤ (oddLeadPals j {s}).card + 11 := by
  cases j with
  | zero =>
    have hcard := oddLeadPals_singleton_card 0 s hs1 hs9
    have hle : ((oddLeadPals 0 {s}).filter (fun P => P % 11 = r)).card ≤ (oddLeadPals 0 {s}).card :=
      Finset.card_filter_le _ _
    simp only [pow_zero] at hcard
    omega
  | succ k =>
    have h := (lemma2_1_block (k + 1) {s} (by omega) (Finset.singleton_nonempty s)
      (by intro x hx; rw [Finset.mem_singleton] at hx; subst hx; exact Finset.mem_Icc.mpr ⟨hs1, hs9⟩)).2 r hr
    rw [abs_le] at h
    omega

lemma oddRemPals_disjoint (M s : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range M) : Set ℕ) (fun j => oddLeadPals j {s}) := by
  intro j₁ _ j₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro P h₁ h₂
  simp only [oddLeadPals, Finset.mem_filter, Finset.mem_Ico] at h₁ h₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : 10 ^ (2 * j₁ + 1) ≤ 10 ^ (2 * j₂) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have hpow : 10 ^ (2 * j₂ + 1) ≤ 10 ^ (2 * j₁) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

lemma card_oddRemPals_le (M s : ℕ) (hs1 : 1 ≤ s) (hs9 : s ≤ 9) :
    9 * (oddRemPals M s).card ≤ 10 ^ M := by
  rw [oddRemPals, Finset.card_biUnion (oddRemPals_disjoint M s)]
  have hsum : ∑ j ∈ Finset.range M, (oddLeadPals j {s}).card = ∑ j ∈ Finset.range M, 10 ^ j :=
    Finset.sum_congr rfl fun j _ => oddLeadPals_singleton_card j s hs1 hs9
  rw [hsum]
  have hg := geom_ten_sum M
  omega

lemma oddRemPals_dev (M s r : ℕ) (hs1 : 1 ≤ s) (hs9 : s ≤ 9) (hr : r < 11) :
    11 * ((oddRemPals M s).filter (fun P => P % 11 = r)).card ≤ (oddRemPals M s).card + 11 * M := by
  rw [oddRemPals, Finset.filter_biUnion, Finset.card_biUnion, Finset.card_biUnion (oddRemPals_disjoint M s),
    Finset.mul_sum]
  · calc ∑ j ∈ Finset.range M, 11 * ((oddLeadPals j {s}).filter (fun P => P % 11 = r)).card
        ≤ ∑ j ∈ Finset.range M, ((oddLeadPals j {s}).card + 11) :=
          Finset.sum_le_sum fun j _ => oddLeadPals_singleton_dev j s r hs1 hs9 hr
      _ = (∑ j ∈ Finset.range M, (oddLeadPals j {s}).card) + 11 * M := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  · intro j₁ h₁ j₂ h₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro P hP₁ hP₂
    exact Finset.disjoint_left.mp (oddRemPals_disjoint M s h₁ h₂ hne)
      (Finset.mem_filter.mp hP₁).1 (Finset.mem_filter.mp hP₂).1

/-- 2-digit prefix function `![a / 10, a % 10]` for `fixedPrefixPals`. -/
def pref2 (a : ℕ) : Fin 2 → ℕ :=
  fun i => if i.1 = 0 then a / 10 else a % 10

lemma fixedPrefix2_mem_props (j a P : ℕ) (hj : 2 ≤ j) (ha1 : 10 ≤ a) (ha9 : a ≤ 99)
    (hP : P ∈ fixedPrefixPals j 2 (pref2 a)) :
    P % 10 = a / 10 ∧ a * 10 ^ (2 * j - 1) ≤ P ∧ P ≤ (a + 1) * 10 ^ (2 * j - 1) := by
  simp only [fixedPrefixPals, Finset.mem_filter, Finset.mem_Ico] at hP
  rcases hP with ⟨⟨hlo, hhi⟩, hpal, hpref⟩
  have hlen := pal_digits_length_of_Ico (2 * j + 1) P (by omega) (by simpa using hlo) hhi
  have hPpos : 0 < P := lt_of_lt_of_le (by positivity) hlo
  have h0_opt := hpref ⟨0, by decide⟩
  have h1_opt := hpref ⟨1, by decide⟩
  dsimp only [pref2] at h0_opt h1_opt
  rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at h0_opt
  rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at h1_opt
  simp only [↓reduceIte, Nat.one_ne_zero] at h0_opt h1_opt
  have ⟨ht0, ht1⟩ := pal_top2_digits (2 * j + 1) P (by omega) (by simpa using hlo) hhi hpal
  have hsub : 2 * j + 1 - 2 = 2 * j - 1 := by omega
  rw [hsub] at ht0 ht1
  have hq : P / 10 ^ (2 * j - 1) = a := by omega
  have hmod10 : P % 10 = a / 10 := by
    have := Nat.digits_def' (by decide : 1 < 10) hPpos
    have hdig0 : (Nat.digits 10 P)[0]'(by omega) = P % 10 := by simp [this]
    omega
  have hdiv_mod := Nat.div_add_mod P (10 ^ (2 * j - 1))
  have hmod_lt := Nat.mod_lt P (by positivity : 0 < 10 ^ (2 * j - 1))
  have hmul : (a + 1) * 10 ^ (2 * j - 1) = a * 10 ^ (2 * j - 1) + 10 ^ (2 * j - 1) := by ring
  rw [hq, mul_comm (10 ^ (2 * j - 1)) a] at hdiv_mod
  exact ⟨hmod10, by omega, by omega⟩

lemma mem_fixedPrefix2_of_pal (j P : ℕ) (hj : 2 ≤ j)
    (hlo : 10 ^ (2 * j) ≤ P) (hhi : P < 10 ^ (2 * j + 1)) (hpal : IsPal P) :
    P ∈ fixedPrefixPals j 2 (pref2 (P / 10 ^ (2 * j - 1))) := by
  have hlen := pal_digits_length_of_Ico (2 * j + 1) P (by omega) (by simpa using hlo) hhi
  have ⟨ht0, ht1⟩ := pal_top2_digits (2 * j + 1) P (by omega) (by simpa using hlo) hhi hpal
  have hsub : 2 * j + 1 - 2 = 2 * j - 1 := by omega
  rw [hsub] at ht0 ht1
  simp only [fixedPrefixPals, Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨hlo, hhi⟩, hpal, fun i => ?_⟩
  rw [List.getElem?_eq_getElem (by omega), Option.some.injEq]
  rcases i with ⟨idx, hidx⟩
  have h01 : idx = 0 ∨ idx = 1 := by omega
  rcases h01 with rfl | rfl
  · simp [pref2, ht0]
  · simp [pref2, ht1]

/-! ### Part D: Master shell partition theorems (even `D = 2h` and odd `D = 2h + 1`) -/

lemma sum_targets_band_ge (L R tgt : ℕ) (hLR : L ≤ R) (htgt : tgt < 110) :
    ((R - L : ℕ) : ℝ) / 110 - 1 ≤
      (((Finset.Ico L R).filter (fun n => n % 110 = tgt)).card : ℝ) := by
  have h := card_Ico_mod110_ge L R tgt hLR htgt
  have hr : ((R - L : ℕ) : ℝ) ≤
      110 * ((((Finset.Ico L R).filter (fun n => n % 110 = tgt)).card : ℝ) + 1) := by
    exact_mod_cast h
  linarith

lemma card_squares_in_shell_le (D sq_hi : ℕ) (hsq : 10 ^ D ≤ sq_hi ^ 2) :
    (@Finset.filter ℕ (fun n => ∃ k : ℕ, k ^ 2 = n) (Classical.decPred _)
      (Finset.Ico (10 ^ (D - 1)) (10 ^ D))).card ≤ sq_hi + 1 := by
  have hsub : @Finset.filter ℕ (fun n => ∃ k : ℕ, k ^ 2 = n) (Classical.decPred _)
      (Finset.Ico (10 ^ (D - 1)) (10 ^ D)) ⊆ (Finset.range (sq_hi + 1)).image (fun k => k ^ 2) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn
    rcases hn with ⟨⟨_, hhi⟩, k, rfl⟩
    rw [Finset.mem_image]
    refine ⟨k, Finset.mem_range.mpr ?_, rfl⟩
    by_contra hge
    push Not at hge
    have : sq_hi ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))

/-- Predicate: `n` is not expressible as `k^2 + P` with a positive base-10 palindrome `P ≥ 1`. -/
def NotPosRep (n : ℕ) : Prop :=
  ¬ ∃ k P : ℕ, IsPal P ∧ 1 ≤ P ∧ k ^ 2 + P = n

/-- Elements of band `b` and residue class `tgt (mod 110)` not expressible as `k^2 + P` (`P ≥ 1`). -/
noncomputable def shellCellMiss (G : ℕ) (b : Fin 10) (tgt : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun n => n % 110 = tgt ∧ NotPosRep n) (Classical.decPred _)
    (Finset.Ico ((1000 + 900 * b.1) * G) ((1000 + 900 * (b.1 + 1)) * G))

lemma shellPosMiss_card_le (D sq_hi : ℕ) (hsq : 10 ^ D ≤ sq_hi ^ 2) :
    (@Finset.filter ℕ NotPosRep (Classical.decPred _)
        (Finset.Ico (10 ^ (D - 1)) (10 ^ D))).card ≤
      (@Finset.filter ℕ InE (Classical.decPred _)
        (Finset.Ico (10 ^ (D - 1)) (10 ^ D))).card + (sq_hi + 1) := by
  classical
  let shellAll := Finset.Ico (10 ^ (D - 1)) (10 ^ D)
  let shellPosMiss := @Finset.filter ℕ NotPosRep (Classical.decPred _) shellAll
  let shellEMiss := @Finset.filter ℕ InE (Classical.decPred _) shellAll
  let shellSq := @Finset.filter ℕ (fun n => ∃ k : ℕ, k ^ 2 = n) (Classical.decPred _) shellAll
  have hsub : shellPosMiss ⊆ shellEMiss ∪ shellSq := by
    intro n hn
    simp only [shellPosMiss, Finset.mem_filter] at hn
    rcases hn with ⟨hnS, hnot⟩
    rw [Finset.mem_union]
    by_cases hsqn : ∃ k : ℕ, k ^ 2 = n
    · exact Or.inr (by simp only [shellSq, Finset.mem_filter]; exact ⟨hnS, hsqn⟩)
    · left
      simp only [shellEMiss, Finset.mem_filter]
      refine ⟨hnS, lt_of_lt_of_le (by positivity) (Finset.mem_Ico.mp hnS).1, ?_⟩
      rintro ⟨k, P, hP, hsum⟩
      rcases eq_or_lt_of_le (Nat.zero_le P) with rfl | hPpos
      · exact hsqn ⟨k, by omega⟩
      · exact hnot ⟨k, P, hP, hPpos, hsum⟩
  have hcard : shellPosMiss.card ≤ shellEMiss.card + shellSq.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  exact le_trans hcard (Nat.add_le_add_left (card_squares_in_shell_le D sq_hi hsq) _)

lemma shellCellMiss_sum_eq (D G : ℕ) (hGpos : 0 < G)
    (hG1000 : 1000 * G = 10 ^ (D - 1)) (hX_eq : 10 ^ D = 10000 * G) :
    ∑ b : Fin 10, ∑ tgt ∈ Finset.range 110, (shellCellMiss G b tgt).card =
      (@Finset.filter ℕ NotPosRep (Classical.decPred _)
        (Finset.Ico (10 ^ (D - 1)) (10 ^ D))).card := by
  classical
  have hband_sum : ∀ b : Fin 10,
      ∑ tgt ∈ Finset.range 110, (shellCellMiss G b tgt).card =
        (@Finset.filter ℕ NotPosRep (Classical.decPred _)
          (Finset.Ico ((1000 + 900 * b.1) * G) ((1000 + 900 * (b.1 + 1)) * G))).card := by
    intro b
    rw [← Finset.card_biUnion]
    · refine congrArg Finset.card ?_
      ext n
      simp only [Finset.mem_biUnion, Finset.mem_range, shellCellMiss, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hn, _, hnr⟩ => ⟨hn, hnr⟩,
        fun ⟨hn, hnr⟩ => ⟨n % 110, Nat.mod_lt _ (by decide), hn, rfl, hnr⟩⟩
    · intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n h₁ h₂
      simp only [shellCellMiss, Finset.mem_filter] at h₁ h₂
      exact hne (h₁.2.1.symm.trans h₂.2.1)
  simp_rw [hband_sum]
  rw [← Finset.card_biUnion]
  · refine congrArg Finset.card ?_
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨b, ⟨hlo, hhi⟩, hnr⟩
      have h1 : 10 ^ (D - 1) ≤ (1000 + 900 * b.1) * G := by
        rw [← hG1000]; exact Nat.mul_le_mul_right G (by omega)
      have h2 : (1000 + 900 * (b.1 + 1)) * G ≤ 10 ^ D := by
        rw [hX_eq]; have := b.2; exact Nat.mul_le_mul_right G (by omega)
      exact ⟨⟨le_trans h1 hlo, lt_of_lt_of_le hhi h2⟩, hnr⟩
    · rintro ⟨⟨hlo, hhi⟩, hnr⟩
      have hlo' : 1000 * G ≤ n := by rw [hG1000]; exact hlo
      have hhi' : n < 10000 * G := by rw [← hX_eq]; exact hhi
      let bi := (n - 1000 * G) / (900 * G)
      have hbi_lt : bi < 10 := by
        dsimp only [bi]
        refine Nat.div_lt_of_lt_mul ?_
        have h9 : 900 * G * 10 = 9000 * G := by ring
        omega
      refine ⟨⟨bi, hbi_lt⟩, ⟨?_, ?_⟩, hnr⟩
      · have hle : 900 * G * bi ≤ n - 1000 * G := Nat.mul_div_le (n - 1000 * G) (900 * G)
        have heq : (1000 + 900 * bi) * G = 1000 * G + 900 * G * bi := by ring
        calc (1000 + 900 * bi) * G
            = 1000 * G + 900 * G * bi := heq
          _ ≤ 1000 * G + (n - 1000 * G) := Nat.add_le_add_left hle _
          _ = n := Nat.add_sub_of_le hlo'
      · have hlt : n - 1000 * G < 900 * G * (bi + 1) := by
          have hdm := Nat.div_add_mod (n - 1000 * G) (900 * G)
          have hml := Nat.mod_lt (n - 1000 * G) (Nat.mul_pos (by decide : 0 < 900) hGpos)
          have hmul : 900 * G * (bi + 1) = 900 * G * bi + 900 * G := by ring
          dsimp only [bi] at hmul ⊢
          omega
        have heq : (1000 + 900 * (bi + 1)) * G = 1000 * G + 900 * G * (bi + 1) := by ring
        calc n
            = 1000 * G + (n - 1000 * G) := (Nat.add_sub_of_le hlo').symm
          _ < 1000 * G + 900 * G * (bi + 1) := Nat.add_lt_add_left hlt _
          _ = (1000 + 900 * (bi + 1)) * G := heq.symm
  · intro b₁ _ b₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_Ico] at h₁ h₂
    have hne' : b₁.1 ≠ b₂.1 := fun heq => hne (Fin.ext heq)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hle : (1000 + 900 * (b₁.1 + 1)) * G ≤ (1000 + 900 * b₂.1) * G :=
        Nat.mul_le_mul_right G (by omega)
      omega
    · have hle : (1000 + 900 * (b₂.1 + 1)) * G ≤ (1000 + 900 * b₁.1) * G :=
        Nat.mul_le_mul_right G (by omega)
      omega

lemma shellCell_card_split (G : ℕ) (b : Fin 10) (tgt : ℕ) :
    ((Finset.Ico ((1000 + 900 * b.1) * G) ((1000 + 900 * (b.1 + 1)) * G)).filter
        (fun n => n % 110 = tgt)).card =
      (shellCellMiss G b tgt).card +
      (@Finset.filter ℕ (fun n => ∃ k P : ℕ, IsPal P ∧ 1 ≤ P ∧ k ^ 2 + P = n)
        (Classical.decPred _)
        ((Finset.Ico ((1000 + 900 * b.1) * G) ((1000 + 900 * (b.1 + 1)) * G)).filter
          (fun n => n % 110 = tgt))).card := by
  classical
  let L := (1000 + 900 * b.1) * G
  let R := (1000 + 900 * (b.1 + 1)) * G
  let Tcell := (Finset.Ico L R).filter (fun n => n % 110 = tgt)
  let Tpos := @Finset.filter ℕ (fun n => ∃ k P : ℕ, IsPal P ∧ 1 ≤ P ∧ k ^ 2 + P = n)
    (Classical.decPred _) Tcell
  have hEq : Tcell = shellCellMiss G b tgt ∪ Tpos := by
    ext n
    simp only [Finset.mem_union, shellCellMiss, Tpos, Tcell, Finset.mem_filter, L, R]
    dsimp only [NotPosRep]
    constructor
    · intro h
      by_cases hrep : ∃ k P : ℕ, IsPal P ∧ 1 ≤ P ∧ k ^ 2 + P = n
      · exact Or.inr ⟨h, hrep⟩
      · exact Or.inl ⟨h.1, h.2, hrep⟩
    · rintro (⟨h1, h2, _⟩ | ⟨h, _⟩)
      · exact ⟨h1, h2⟩
      · exact h
  have hDisj : Disjoint (shellCellMiss G b tgt) Tpos := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [shellCellMiss, Tpos, Finset.mem_filter] at h1 h2
    exact h1.2.2 h2.2
  change Tcell.card = (shellCellMiss G b tgt).card + Tpos.card
  rw [hEq, Finset.card_union_of_disjoint hDisj]

/-! #### Even-shell (`D = 2h`) helper lemmas -/

lemma scale_even_unit (h : ℕ) (hh : 3 ≤ h) :
    ((10 ^ 8 : ℝ) * (10 ^ (h - 2) : ℝ)) ^ 2 * ((10 ^ (2 * h - 4) : ℕ) : ℝ) =
      (((100000000 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) * ((10 ^ (2 * h) : ℕ) : ℝ) ^ 2 := by
  have hnat : (10 ^ 8 * 10 ^ (h - 2)) ^ 2 * 10 ^ (2 * h - 4) = 100000000 * (10 ^ (2 * h)) ^ 2 := by
    have h1 : (10 ^ 8 * 10 ^ (h - 2)) ^ 2 * 10 ^ (2 * h - 4) =
        10 ^ (16 + 2 * (h - 2) + (2 * h - 4)) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      exact congrArg (10 ^ ·) (by omega)
    have h2 : 100000000 * (10 ^ (2 * h)) ^ 2 = 10 ^ (8 + 4 * h) := by
      have h108 : (100000000 : ℕ) = 10 ^ 8 := by decide
      rw [h108, ← pow_mul, ← pow_add]
      exact congrArg (10 ^ ·) (by ring)
    rw [h1, h2]
    exact congrArg (10 ^ ·) (by omega)
  have hreal : (((10 ^ 8 * 10 ^ (h - 2) : ℕ) : ℝ)) ^ 2 * ((10 ^ (2 * h - 4) : ℕ) : ℝ) =
      ((100000000 : ℕ) : ℝ) * ((10 ^ (2 * h) : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hnat
  push_cast at hreal ⊢
  linarith

lemma scale_even_re (h : ℕ) (hh : 3 ≤ h) :
    ((10 ^ 8 : ℝ) * ((10 ^ (h - 2) : ℝ) / 9)) ^ 2 * ((10 ^ (2 * h - 4) : ℕ) : ℝ) =
      (((100000000 : ℕ) : ℝ) / ((81 : ℕ) : ℝ)) * ((10 ^ (2 * h) : ℕ) : ℝ) ^ 2 := by
  have hu := scale_even_unit h hh
  have hring : ((10 ^ 8 : ℝ) * ((10 ^ (h - 2) : ℝ) / 9)) ^ 2 * ((10 ^ (2 * h - 4) : ℕ) : ℝ) =
      (((10 ^ 8 : ℝ) * (10 ^ (h - 2) : ℝ)) ^ 2 * ((10 ^ (2 * h - 4) : ℕ) : ℝ)) / 81 := by ring
  rw [hring, hu]
  push_cast
  ring

lemma scale_even_ro (h : ℕ) (hh : 3 ≤ h) :
    ((10 ^ 8 : ℝ) * ((10 ^ (h - 1) : ℝ) / 9)) ^ 2 * ((10 ^ (2 * h - 4) : ℕ) : ℝ) =
      (((10000000000 : ℕ) : ℝ) / ((81 : ℕ) : ℝ)) * ((10 ^ (2 * h) : ℕ) : ℝ) ^ 2 := by
  have h10 : (10 ^ (h - 1) : ℝ) = 10 * (10 ^ (h - 2) : ℝ) := by
    have : 10 ^ (h - 1) = 10 * 10 ^ (h - 2) := by
      rw [← pow_succ']
      exact congrArg (10 ^ ·) (by omega)
    exact_mod_cast this
  rw [h10]
  have hu := scale_even_unit h hh
  have hring : ((10 ^ 8 : ℝ) * (10 * (10 ^ (h - 2) : ℝ) / 9)) ^ 2 * ((10 ^ (2 * h - 4) : ℕ) : ℝ) =
      100 * (((10 ^ 8 : ℝ) * (10 ^ (h - 2) : ℝ)) ^ 2 * ((10 ^ (2 * h - 4) : ℕ) : ℝ)) / 81 := by ring
  rw [hring, hu]
  push_cast
  ring

noncomputable def even_allPairs (h L R tgt : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc 1 9).biUnion fun s =>
    bandPairs (evenRemPals (h - 2) s) L R tgt ∪
    bandPairs (evenLead1Pals (h - 1) s) L R tgt ∪
    ((Finset.range 10).biUnion fun d => bandPairs (evenPrefix2Pals h (10 * s + d)) L R tgt) ∪
    bandPairs (oddRemPals (h - 1) s) L R tgt ∪
    ((Finset.range 10).biUnion fun d =>
      bandPairs (fixedPrefixPals (h - 1) 2 (pref2 (10 * s + d))) L R tgt)

lemma even_allPairs_card_le (h L R tgt : ℕ) :
    ((even_allPairs h L R tgt).card : ℝ) ≤ ∑ s ∈ Finset.Icc 1 9,
      (((bandPairs (evenRemPals (h - 2) s) L R tgt).card : ℝ) +
       ((bandPairs (evenLead1Pals (h - 1) s) L R tgt).card : ℝ) +
       (∑ d ∈ Finset.range 10, ((bandPairs (evenPrefix2Pals h (10 * s + d)) L R tgt).card : ℝ)) +
       ((bandPairs (oddRemPals (h - 1) s) L R tgt).card : ℝ) +
       (∑ d ∈ Finset.range 10, ((bandPairs (fixedPrefixPals (h - 1) 2 (pref2 (10 * s + d))) L R tgt).card : ℝ))) := by
  have h1 : (even_allPairs h L R tgt).card ≤ ∑ s ∈ Finset.Icc 1 9,
      ((bandPairs (evenRemPals (h - 2) s) L R tgt).card +
       (bandPairs (evenLead1Pals (h - 1) s) L R tgt).card +
       (∑ d ∈ Finset.range 10, (bandPairs (evenPrefix2Pals h (10 * s + d)) L R tgt).card) +
       (bandPairs (oddRemPals (h - 1) s) L R tgt).card +
       (∑ d ∈ Finset.range 10, (bandPairs (fixedPrefixPals (h - 1) 2 (pref2 (10 * s + d))) L R tgt).card)) := by
    rw [even_allPairs]
    refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun s _ => ?_)
    have u1 := Finset.card_union_le
      (bandPairs (evenRemPals (h - 2) s) L R tgt ∪ bandPairs (evenLead1Pals (h - 1) s) L R tgt ∪
        ((Finset.range 10).biUnion fun d => bandPairs (evenPrefix2Pals h (10 * s + d)) L R tgt) ∪
        bandPairs (oddRemPals (h - 1) s) L R tgt)
      ((Finset.range 10).biUnion fun d => bandPairs (fixedPrefixPals (h - 1) 2 (pref2 (10 * s + d))) L R tgt)
    have u2 := Finset.card_union_le
      (bandPairs (evenRemPals (h - 2) s) L R tgt ∪ bandPairs (evenLead1Pals (h - 1) s) L R tgt ∪
        ((Finset.range 10).biUnion fun d => bandPairs (evenPrefix2Pals h (10 * s + d)) L R tgt))
      (bandPairs (oddRemPals (h - 1) s) L R tgt)
    have u3 := Finset.card_union_le
      (bandPairs (evenRemPals (h - 2) s) L R tgt ∪ bandPairs (evenLead1Pals (h - 1) s) L R tgt)
      ((Finset.range 10).biUnion fun d => bandPairs (evenPrefix2Pals h (10 * s + d)) L R tgt)
    have u4 := Finset.card_union_le
      (bandPairs (evenRemPals (h - 2) s) L R tgt)
      (bandPairs (evenLead1Pals (h - 1) s) L R tgt)
    have b1 : ((Finset.range 10).biUnion fun d => bandPairs (evenPrefix2Pals h (10 * s + d)) L R tgt).card ≤
        ∑ d ∈ Finset.range 10, (bandPairs (evenPrefix2Pals h (10 * s + d)) L R tgt).card :=
      Finset.card_biUnion_le
    have b2 : ((Finset.range 10).biUnion fun d => bandPairs (fixedPrefixPals (h - 1) 2 (pref2 (10 * s + d))) L R tgt).card ≤
        ∑ d ∈ Finset.range 10, (bandPairs (fixedPrefixPals (h - 1) 2 (pref2 (10 * s + d))) L R tgt).card :=
      Finset.card_biUnion_le
    omega
  exact_mod_cast h1

lemma even_Tpos_card_le (h : ℕ) (hh : 3 ≤ h) (b : Fin 10) (tgt : ℕ) (htgt : tgt < 110) :
    (@Finset.filter ℕ (fun n => ∃ k P : ℕ, IsPal P ∧ 1 ≤ P ∧ k ^ 2 + P = n)
        (Classical.decPred _)
        ((Finset.Ico ((1000 + 900 * b.1) * 10 ^ (2 * h - 4))
          ((1000 + 900 * (b.1 + 1)) * 10 ^ (2 * h - 4))).filter (fun n => n % 110 = tgt))).card ≤
      (even_allPairs h ((1000 + 900 * b.1) * 10 ^ (2 * h - 4))
        ((1000 + 900 * (b.1 + 1)) * 10 ^ (2 * h - 4)) tgt).card := by
  classical
  let X := 10 ^ (2 * h)
  let G := 10 ^ (2 * h - 4)
  let L := (1000 + 900 * b.1) * G
  let R := (1000 + 900 * (b.1 + 1)) * G
  let Tpos := @Finset.filter ℕ (fun n => ∃ k P : ℕ, IsPal P ∧ 1 ≤ P ∧ k ^ 2 + P = n)
    (Classical.decPred _) ((Finset.Ico L R).filter (fun n => n % 110 = tgt))
  have hX_eq : X = 10000 * G := by
    dsimp only [X, G]
    have hpow : 10 ^ (2 * h) = 10 ^ 4 * 10 ^ (2 * h - 4) := by
      rw [← pow_add]; exact congrArg (10 ^ ·) (by omega)
    have h104 : (10 ^ 4 : ℕ) = 10000 := by decide
    rw [hpow, h104]
  have hR_le_X : R ≤ X := by
    dsimp only [R]; rw [hX_eq]; have := b.2; exact Nat.mul_le_mul_right G (by omega)
  have hex : ∀ n ∈ Tpos, ∃ p ∈ even_allPairs h L R tgt, p.2 ^ 2 + p.1 = n := by
    intro n hn
    simp only [Tpos, Finset.mem_filter, Finset.mem_Ico] at hn
    rcases hn with ⟨⟨⟨hlo, hhi⟩, hmod⟩, k, P, hP, hP1, hsum⟩
    have hP_lt_R : P < R := by omega
    have hP_lt_X : P < X := lt_of_lt_of_le hP_lt_R hR_le_X
    have hk_lt_R : k < R := by
      have : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_self k
      omega
    have hk_root : k ∈ bandRoots L R tgt P := by
      simp only [bandRoots, Finset.mem_filter, Finset.mem_range]
      refine ⟨hk_lt_R, by omega, by omega, ?_⟩
      rw [hsum, hmod, Nat.mod_eq_of_lt htgt]
    let lenP := (Nat.digits 10 P).length
    have hlen_le : lenP ≤ 2 * h := (Nat.digits_length_le_iff (by decide : 1 < 10) P).mpr hP_lt_X
    have hlen_pos : 1 ≤ lenP := by
      have : Nat.digits 10 P ≠ [] := (Nat.digits_ne_nil_iff_ne_zero).mpr (by omega)
      exact List.length_pos_iff.mpr this
    have hP_lo : 10 ^ (lenP - 1) ≤ P :=
      (Nat.lt_digits_length_iff (by decide : 1 < 10) P).mp (by omega)
    have hP_hi : P < 10 ^ lenP :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) P).mp le_rfl
    let s := P % 10
    have hs_eq : P / 10 ^ (lenP - 1) = s := pal_mod10_eq_top_digit lenP P hlen_pos hP_lo hP_hi hP
    have hs1 : 1 ≤ s := by
      have : 1 ≤ P / 10 ^ (lenP - 1) := Nat.div_pos hP_lo (by positivity)
      omega
    have hs9 : s ≤ 9 := by have := Nat.mod_lt P (by decide : 0 < 10); omega
    have hs_mem : s ∈ Finset.Icc 1 9 := Finset.mem_Icc.mpr ⟨hs1, hs9⟩
    refine ⟨⟨P, k⟩, ?_, hsum⟩
    rw [even_allPairs, Finset.mem_biUnion]
    refine ⟨s, hs_mem, ?_⟩
    simp only [Finset.mem_union]
    by_cases hL0 : lenP = 2 * h
    · left; left; right
      rw [Finset.mem_biUnion]
      let a := P / 10 ^ (2 * h - 2)
      have ha_div : a / 10 = s := by
        have h1 : P / 10 ^ (2 * h - 2) / 10 = P / 10 ^ (2 * h - 1) := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ]
          exact congrArg (P / 10 ^ ·) (by omega)
        rw [h1, ← hL0]; exact hs_eq
      have hd_lt : a % 10 < 10 := Nat.mod_lt a (by decide)
      have ha_eq : 10 * s + a % 10 = a := by omega
      refine ⟨a % 10, Finset.mem_range.mpr hd_lt, ?_⟩
      rw [ha_eq, bandPairs, Finset.mem_sigma]
      refine ⟨?_, hk_root⟩
      simp only [evenPrefix2Pals, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hL0 ▸ hP_lo, hL0 ▸ hP_hi⟩, hP, rfl⟩
    · by_cases hL1 : lenP = 2 * h - 1
      · right
        rw [Finset.mem_biUnion]
        let a := P / 10 ^ (2 * (h - 1) - 1)
        have ha_div : a / 10 = s := by
          have h1 : P / 10 ^ (2 * (h - 1) - 1) / 10 = P / 10 ^ (lenP - 1) := by
            rw [Nat.div_div_eq_div_mul, ← pow_succ]
            exact congrArg (P / 10 ^ ·) (by omega)
          rw [h1]; exact hs_eq
        have hd_lt : a % 10 < 10 := Nat.mod_lt a (by decide)
        have ha_eq : 10 * s + a % 10 = a := by omega
        refine ⟨a % 10, Finset.mem_range.mpr hd_lt, ?_⟩
        rw [ha_eq, bandPairs, Finset.mem_sigma]
        refine ⟨?_, hk_root⟩
        have hlo1 : 10 ^ (2 * (h - 1)) ≤ P := by
          have : 2 * (h - 1) = lenP - 1 := by omega
          rw [this]; exact hP_lo
        have hhi1 : P < 10 ^ (2 * (h - 1) + 1) := by
          have : 2 * (h - 1) + 1 = lenP := by omega
          rw [this]; exact hP_hi
        exact mem_fixedPrefix2_of_pal (h - 1) P (by omega) hlo1 hhi1 hP
      · by_cases hL2 : lenP = 2 * h - 2
        · left; left; left; right
          rw [bandPairs, Finset.mem_sigma]
          refine ⟨?_, hk_root⟩
          simp only [evenLead1Pals, Finset.mem_filter, Finset.mem_Ico]
          have h1 : 2 * (h - 1) - 1 = lenP - 1 := by omega
          have h2 : 2 * (h - 1) = lenP := by omega
          exact ⟨⟨h1 ▸ hP_lo, h2 ▸ hP_hi⟩, hP, rfl⟩
        · rcases Nat.even_or_odd lenP with ⟨m, hm⟩ | ⟨j, hj⟩
          · left; left; left; left
            rw [bandPairs, Finset.mem_sigma]
            refine ⟨?_, hk_root⟩
            rw [evenRemPals, Finset.mem_biUnion]
            refine ⟨m - 1, Finset.mem_range.mpr (by omega), ?_⟩
            simp only [evenLead1Pals, Finset.mem_filter, Finset.mem_Ico]
            have h1 : 2 * (m - 1 + 1) - 1 = lenP - 1 := by omega
            have h2 : 2 * (m - 1 + 1) = lenP := by omega
            exact ⟨⟨h1 ▸ hP_lo, h2 ▸ hP_hi⟩, hP, rfl⟩
          · left; right
            rw [bandPairs, Finset.mem_sigma]
            refine ⟨?_, hk_root⟩
            rw [oddRemPals, Finset.mem_biUnion]
            refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
            simp only [oddLeadPals, Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
            have h1 : 2 * j = lenP - 1 := by omega
            have h2 : 2 * j + 1 = lenP := by omega
            exact ⟨⟨h1 ▸ hP_lo, h2 ▸ hP_hi⟩, hP, rfl⟩
  choose f hf_mem hf_eq using hex
  change Tpos.card ≤ (even_allPairs h L R tgt).card
  exact Finset.card_le_card_of_injOn (fun n => if hn : n ∈ Tpos then f n hn else ⟨0, 0⟩)
    (fun n hn => by
      have hn' := Finset.mem_coe.mp hn
      simp only [hn', ↓reduceDIte]; exact Finset.mem_coe.mpr (hf_mem n hn'))
    (fun n₁ h₁ n₂ h₂ heq => by
      have h₁' := Finset.mem_coe.mp h₁
      have h₂' := Finset.mem_coe.mp h₂
      simp only [h₁', h₂', ↓reduceDIte] at heq
      rw [← hf_eq n₁ h₁', ← hf_eq n₂ h₂', heq])

lemma even_digit_s_bound (h : ℕ) (hh : 3 ≤ h) (b : Fin 10) (tgt s : ℕ)
    (hs1 : 1 ≤ s) (hs9 : s ≤ 9) :
    ((bandPairs (evenRemPals (h - 2) s) ((1000 + 900 * b.1) * 10 ^ (2 * h - 4))
        ((1000 + 900 * (b.1 + 1)) * 10 ^ (2 * h - 4)) tgt).card : ℝ) +
    ((bandPairs (evenLead1Pals (h - 1) s) ((1000 + 900 * b.1) * 10 ^ (2 * h - 4))
        ((1000 + 900 * (b.1 + 1)) * 10 ^ (2 * h - 4)) tgt).card : ℝ) +
    (∑ d ∈ Finset.range 10, ((bandPairs (evenPrefix2Pals h (10 * s + d))
        ((1000 + 900 * b.1) * 10 ^ (2 * h - 4))
        ((1000 + 900 * (b.1 + 1)) * 10 ^ (2 * h - 4)) tgt).card : ℝ)) +
    ((bandPairs (oddRemPals (h - 1) s) ((1000 + 900 * b.1) * 10 ^ (2 * h - 4))
        ((1000 + 900 * (b.1 + 1)) * 10 ^ (2 * h - 4)) tgt).card : ℝ) +
    (∑ d ∈ Finset.range 10, ((bandPairs (fixedPrefixPals (h - 1) 2 (pref2 (10 * s + d)))
        ((1000 + 900 * b.1) * 10 ^ (2 * h - 4))
        ((1000 + 900 * (b.1 + 1)) * 10 ^ (2 * h - 4)) tgt).card : ℝ)) ≤
      (c10 tgt s * c11Even tgt : ℝ) *
        ((((evenEvSum b).get s : ℝ) * ((10 ^ (2 * h) : ℕ) : ℝ)) / (110 * (10 ^ 8 : ℝ))) +
      (c10 tgt s : ℝ) *
        ((((evenOdSum b).get s : ℝ) * ((10 ^ (2 * h) : ℕ) : ℝ)) / (110 * (10 ^ 8 : ℝ))) +
      (c10 tgt s * c11Even tgt : ℝ) * ((10 ^ (h - 2) : ℝ) * 10 / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
      (c10 tgt s : ℝ) * ((10 ^ (h - 1) : ℝ) / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
      (c10 tgt s : ℝ) * ((100 + 11 * (h : ℝ)) * (((10 ^ h : ℕ) : ℝ) / 110 + 1)) := by
  let X := 10 ^ (2 * h)
  let G := 10 ^ (2 * h - 4)
  let sq_hi := 10 ^ h
  have hGpos : 0 < G := by dsimp only [G]; positivity
  have hX_eq : X = 10000 * G := by
    dsimp only [X, G]
    have hpow : 10 ^ (2 * h) = 10 ^ 4 * 10 ^ (2 * h - 4) := by
      rw [← pow_add]; exact congrArg (10 ^ ·) (by omega)
    have h104 : (10 ^ 4 : ℕ) = 10000 := by decide
    rw [hpow, h104]
  have hG10 : 10 * G = 10 ^ (2 * h - 3) := by
    dsimp only [G]; rw [← pow_succ']; exact congrArg (10 ^ ·) (by omega)
  have hG100 : 100 * G = 10 ^ (2 * h - 2) := by
    dsimp only [G]
    have h102 : (10 ^ 2 : ℕ) = 100 := by decide
    rw [← h102, ← pow_add]; exact congrArg (10 ^ ·) (by omega)
  have hsq_eq : X = sq_hi ^ 2 := by
    dsimp only [X, sq_hi]; rw [← pow_mul, mul_comm]
  have hLR : 1000 + 900 * b.1 ≤ 1000 + 900 * (b.1 + 1) := by omega
  have hR_le_sq : (1000 + 900 * (b.1 + 1)) * G ≤ sq_hi ^ 2 := by
    rw [← hsq_eq, hX_eq]; have := b.2; exact Nat.mul_le_mul_right G (by omega)
  have ⟨ht0_val, ht0_sum⟩ := even_t0_sound b s hs1 hs9
  have ⟨ht1_val, ht1_sum⟩ := even_t1_sound b s hs1 hs9
  -- 1. `evenRemPals (h - 2) s`
  have hre_card : ((evenRemPals (h - 2) s).card : ℝ) ≤ (10 ^ (h - 2) : ℝ) / 9 := by
    have := card_evenRemPals_le (h - 2) s
    have hr : (9 : ℝ) * ((evenRemPals (h - 2) s).card : ℝ) ≤ (10 ^ (h - 2) : ℝ) := by exact_mod_cast this
    linarith
  have hre_le := bandPairs_even_le (evenRemPals (h - 2) s) s 100000000 81
    (1000 + 900 * b.1) (1000 + 900 * (b.1 + 1)) 0 10 (evenReWit b).1 (evenReWit b).2 G X tgt
    ((10 ^ (h - 2) : ℝ) / 9) hLR (even_re_valid b) (by decide) (by positivity) hre_card (scale_even_re h hh)
    (fun P hP => by
      rw [evenRemPals, Finset.mem_biUnion] at hP
      rcases hP with ⟨k, hk, hPk⟩
      simp only [evenLead1Pals, Finset.mem_filter, Finset.mem_Ico] at hPk
      have hlen := pal_digits_length_of_Ico (2 * (k + 1)) P (by omega) hPk.1.1 hPk.1.2
      have hdvd := lemma1_1_even_pal_dvd_11 P hPk.2.1 ⟨k + 1, by omega⟩
      have hlt : P < 10 * G := by
        rw [hG10]
        have hk' := Finset.mem_range.mp hk
        exact lt_of_lt_of_le hPk.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
      exact ⟨hPk.2.2, hdvd, by rw [zero_mul]; exact Nat.zero_le P, le_of_lt hlt⟩)
  -- 2. `evenLead1Pals (h - 1) s`
  have ht2_card : ((evenLead1Pals (h - 1) s).card : ℝ) ≤ (10 ^ (h - 2) : ℝ) := by
    have := card_evenLead1Pals_le (h - 1) s (by omega)
    have hsub : h - 1 - 1 = h - 2 := by omega
    rw [hsub] at this; exact_mod_cast this
  have ht2_le := bandPairs_even_le (evenLead1Pals (h - 1) s) s 100000000 1
    (1000 + 900 * b.1) (1000 + 900 * (b.1 + 1)) (10 * s) (10 * (s + 1))
    (evenT2Wit b s).1 (evenT2Wit b s).2 G X tgt (10 ^ (h - 2) : ℝ) hLR
    (even_t2_valid b s hs1 hs9) (by decide) (by positivity) ht2_card (scale_even_unit h hh)
    (fun P hP => by
      simp only [evenLead1Pals, Finset.mem_filter, Finset.mem_Ico] at hP
      have hlen := pal_digits_length_of_Ico (2 * (h - 1)) P (by omega) hP.1.1 hP.1.2
      have hdvd := lemma1_1_even_pal_dvd_11 P hP.2.1 ⟨h - 1, by omega⟩
      have htop := pal_mod10_eq_top_digit (2 * (h - 1)) P (by omega) hP.1.1 hP.1.2 hP.2.1
      rw [hP.2.2] at htop
      have hpow : 10 ^ (2 * (h - 1) - 1) = 10 * G := by
        rw [hG10]; exact congrArg (10 ^ ·) (by omega)
      rw [hpow] at htop
      have hdm := Nat.div_add_mod P (10 * G)
      have hml := Nat.mod_lt P (Nat.mul_pos (by decide : 0 < 10) hGpos)
      rw [htop] at hdm
      have h1 : 10 * s * G = 10 * G * s := by ring
      have h2 : 10 * (s + 1) * G = 10 * G * s + 10 * G := by ring
      exact ⟨hP.2.2, hdvd, by omega, by omega⟩)
  -- 3. `evenPrefix2Pals h (10 * s + d)` for `d < 10`
  have ht0_le : ∑ d ∈ Finset.range 10,
        ((bandPairs (evenPrefix2Pals h (10 * s + d)) ((1000 + 900 * b.1) * G)
          ((1000 + 900 * (b.1 + 1)) * G) tgt).card : ℝ) ≤
      (c10 tgt s * c11Even tgt : ℝ) *
        (((∑ d ∈ Finset.range 10, (((evenT0Wits b s).getD d (0, 0)).1 - ((evenT0Wits b s).getD d (0, 0)).2) : ℕ) : ℝ) *
          (X : ℝ) / (110 * (10 ^ 8 : ℝ))) +
      (c10 tgt s * c11Even tgt : ℝ) * (10 * (10 ^ (h - 2) : ℝ)) := by
    have hstep : ∀ d ∈ Finset.range 10,
        ((bandPairs (evenPrefix2Pals h (10 * s + d)) ((1000 + 900 * b.1) * G)
          ((1000 + 900 * (b.1 + 1)) * G) tgt).card : ℝ) ≤
          (c10 tgt s * c11Even tgt : ℝ) *
            (((((evenT0Wits b s).getD d (0, 0)).1 - ((evenT0Wits b s).getD d (0, 0)).2 : ℕ) : ℝ) *
              (X : ℝ) / (110 * (10 ^ 8 : ℝ))) +
          (c10 tgt s * c11Even tgt : ℝ) * (10 ^ (h - 2) : ℝ) := by
      intro d hd
      have hd10 := Finset.mem_range.mp hd
      have hc_le : ((evenPrefix2Pals h (10 * s + d)).card : ℝ) ≤ (10 ^ (h - 2) : ℝ) := by
        exact_mod_cast card_evenPrefix2Pals_le h (10 * s + d) (by omega)
      have hb := bandPairs_even_le (evenPrefix2Pals h (10 * s + d)) s 100000000 1
        (1000 + 900 * b.1) (1000 + 900 * (b.1 + 1)) (100 * (10 * s + d)) (100 * (10 * s + d + 1))
        ((evenT0Wits b s).getD d (0, 0)).1 ((evenT0Wits b s).getD d (0, 0)).2 G X tgt
        (10 ^ (h - 2) : ℝ) hLR (ht0_val d hd10) (by decide) (by positivity) hc_le (scale_even_unit h hh)
        (fun P hP => by
          simp only [evenPrefix2Pals, Finset.mem_filter, Finset.mem_Ico] at hP
          have hlen := pal_digits_length_of_Ico (2 * h) P (by omega) hP.1.1 hP.1.2
          have hdvd := lemma1_1_even_pal_dvd_11 P hP.2.1 ⟨h, by omega⟩
          have ⟨ht0, _⟩ := pal_top2_digits (2 * h) P (by omega) hP.1.1 hP.1.2 hP.2.1
          have ht0' : (Nat.digits 10 P)[0]'(by omega) = (10 * s + d) / 10 :=
            ht0.trans (congrArg (· / 10) hP.2.2)
          have hPpos : 0 < P := lt_of_lt_of_le (by positivity) hP.1.1
          have hdig0 : (Nat.digits 10 P)[0]'(by omega) = P % 10 := by
            have := Nat.digits_def' (by decide : 1 < 10) hPpos; simp [this]
          have hmod_eq : P % 10 = (10 * s + d) / 10 := hdig0.symm.trans ht0'
          have hmod10 : P % 10 = s := by omega
          have hdm := Nat.div_add_mod P (10 ^ (2 * h - 2))
          have hml := Nat.mod_lt P (by positivity : 0 < 10 ^ (2 * h - 2))
          rw [hP.2.2, ← hG100] at hdm
          rw [← hG100] at hml
          have h1 : 100 * (10 * s + d) * G = 100 * G * (10 * s + d) := by ring
          have h2 : 100 * (10 * s + d + 1) * G = 100 * G * (10 * s + d) + 100 * G := by ring
          exact ⟨hmod10, hdvd, by omega, by omega⟩)
      have hc0 : (0 : ℝ) ≤ (c10 tgt s * c11Even tgt : ℝ) := by positivity
      have hcc : (c10 tgt s * c11Even tgt : ℝ) * ((evenPrefix2Pals h (10 * s + d)).card : ℝ) ≤
          (c10 tgt s * c11Even tgt : ℝ) * (10 ^ (h - 2) : ℝ) := mul_le_mul_of_nonneg_left hc_le hc0
      linarith
    calc ∑ d ∈ Finset.range 10,
            ((bandPairs (evenPrefix2Pals h (10 * s + d)) ((1000 + 900 * b.1) * G)
              ((1000 + 900 * (b.1 + 1)) * G) tgt).card : ℝ)
        ≤ ∑ d ∈ Finset.range 10,
            ((c10 tgt s * c11Even tgt : ℝ) *
              (((((evenT0Wits b s).getD d (0, 0)).1 - ((evenT0Wits b s).getD d (0, 0)).2 : ℕ) : ℝ) *
                (X : ℝ) / (110 * (10 ^ 8 : ℝ))) +
             (c10 tgt s * c11Even tgt : ℝ) * (10 ^ (h - 2) : ℝ)) := Finset.sum_le_sum hstep
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, ← Nat.cast_sum]
          simp only [Nat.cast_ofNat]
          ring
  -- 4. `oddRemPals (h - 1) s`
  have hro_card : ((oddRemPals (h - 1) s).card : ℝ) ≤ (10 ^ (h - 1) : ℝ) / 9 := by
    have := card_oddRemPals_le (h - 1) s hs1 hs9
    have hr : (9 : ℝ) * ((oddRemPals (h - 1) s).card : ℝ) ≤ (10 ^ (h - 1) : ℝ) := by exact_mod_cast this
    linarith
  have hro_le := bandPairs_odd_le (oddRemPals (h - 1) s) s 10000000000 81
    (1000 + 900 * b.1) (1000 + 900 * (b.1 + 1)) 0 10 (evenRoWit b).1 (evenRoWit b).2 G X tgt
    (11 * (h - 1)) sq_hi ((10 ^ (h - 1) : ℝ) / 9) hLR (even_ro_valid b) (by decide)
    (by positivity) hro_card hR_le_sq (scale_even_ro h hh)
    (fun r hr => oddRemPals_dev (h - 1) s r hs1 hs9 hr)
    (fun P hP => by
      rw [oddRemPals, Finset.mem_biUnion] at hP
      rcases hP with ⟨j, hj, hPj⟩
      simp only [oddLeadPals, Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton] at hPj
      have hlt : P < 10 * G := by
        rw [hG10]
        have hj' := Finset.mem_range.mp hj
        exact lt_of_lt_of_le hPj.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
      exact ⟨hPj.2.2, by rw [zero_mul]; exact Nat.zero_le P, le_of_lt hlt⟩)
  -- 5. `fixedPrefixPals (h - 1) 2 (pref2 (10 * s + d))` for `d < 10`
  have ht1_le : ∑ d ∈ Finset.range 10,
        ((bandPairs (fixedPrefixPals (h - 1) 2 (pref2 (10 * s + d)))
          ((1000 + 900 * b.1) * G) ((1000 + 900 * (b.1 + 1)) * G) tgt).card : ℝ) ≤
      (c10 tgt s : ℝ) *
        (((∑ d ∈ Finset.range 10, (((evenT1Wits b s).getD d (0, 0)).1 - ((evenT1Wits b s).getD d (0, 0)).2) : ℕ) : ℝ) *
          (X : ℝ) / (110 * (10 ^ 8 : ℝ))) +
      (c10 tgt s : ℝ) * (10 * (10 ^ (h - 2) : ℝ)) +
      (c10 tgt s : ℝ) * (100 * ((sq_hi : ℝ) / 110 + 1)) := by
    have hstep : ∀ d ∈ Finset.range 10,
        ((bandPairs (fixedPrefixPals (h - 1) 2 (pref2 (10 * s + d)))
          ((1000 + 900 * b.1) * G) ((1000 + 900 * (b.1 + 1)) * G) tgt).card : ℝ) ≤
          (c10 tgt s : ℝ) *
            (((((evenT1Wits b s).getD d (0, 0)).1 - ((evenT1Wits b s).getD d (0, 0)).2 : ℕ) : ℝ) *
              (X : ℝ) / (110 * (10 ^ 8 : ℝ))) +
          (c10 tgt s : ℝ) * (10 ^ (h - 2) : ℝ) +
          (c10 tgt s : ℝ) * (10 * ((sq_hi : ℝ) / 110 + 1)) := by
      intro d hd
      have hd10 := Finset.mem_range.mp hd
      have hfix := lemma2_1_fixed_prefix (h - 1) 2 (pref2 (10 * s + d)) (by decide) (by omega)
        (fun _ => by simp only [pref2, ↓reduceIte]; omega)
        (fun i => by rcases i with ⟨idx, _⟩; simp only [pref2]; split_ifs <;> omega)
      have hc_eq : (fixedPrefixPals (h - 1) 2 (pref2 (10 * s + d))).card = 10 ^ (h - 2) :=
        hfix.1.trans (congrArg (10 ^ ·) (by omega))
      have hc_le : ((fixedPrefixPals (h - 1) 2 (pref2 (10 * s + d))).card : ℝ) ≤ (10 ^ (h - 2) : ℝ) := by
        exact_mod_cast le_of_eq hc_eq
      have hdev : ∀ r < 11, 11 * ((fixedPrefixPals (h - 1) 2 (pref2 (10 * s + d))).filter (fun P => P % 11 = r)).card ≤
          (fixedPrefixPals (h - 1) 2 (pref2 (10 * s + d))).card + 10 := by
        intro r hr
        have := hfix.2 r hr
        rw [abs_le] at this
        omega
      have hb := bandPairs_odd_le (fixedPrefixPals (h - 1) 2 (pref2 (10 * s + d))) s 100000000 1
        (1000 + 900 * b.1) (1000 + 900 * (b.1 + 1)) (10 * (10 * s + d)) (10 * (10 * s + d + 1))
        ((evenT1Wits b s).getD d (0, 0)).1 ((evenT1Wits b s).getD d (0, 0)).2 G X tgt
        10 sq_hi (10 ^ (h - 2) : ℝ) hLR (ht1_val d hd10) (by decide) (by positivity) hc_le
        hR_le_sq (scale_even_unit h hh) hdev
        (fun P hP => by
          have ⟨hm10, hloP, hhiP⟩ := fixedPrefix2_mem_props (h - 1) (10 * s + d) P (by omega) (by omega) (by omega) hP
          have hpow : 10 ^ (2 * (h - 1) - 1) = 10 * G := by
            rw [hG10]; exact congrArg (10 ^ ·) (by omega)
          rw [hpow] at hloP hhiP
          have h1 : 10 * (10 * s + d) * G = (10 * s + d) * (10 * G) := by ring
          have h2 : 10 * (10 * s + d + 1) * G = (10 * s + d + 1) * (10 * G) := by ring
          exact ⟨by omega, by omega, by omega⟩)
      have hc0 : (0 : ℝ) ≤ (c10 tgt s : ℝ) := by positivity
      have hmul10 : (c10 tgt s : ℝ) * ((10 : ℕ) : ℝ) * ((sq_hi : ℝ) / 110 + 1) =
          (c10 tgt s : ℝ) * (10 * ((sq_hi : ℝ) / 110 + 1)) := by push_cast; ring
      rw [hmul10] at hb
      have hcc : (c10 tgt s : ℝ) * ((fixedPrefixPals (h - 1) 2 (pref2 (10 * s + d))).card : ℝ) ≤
          (c10 tgt s : ℝ) * (10 ^ (h - 2) : ℝ) := mul_le_mul_of_nonneg_left hc_le hc0
      linarith
    calc ∑ d ∈ Finset.range 10,
            ((bandPairs (fixedPrefixPals (h - 1) 2 (pref2 (10 * s + d)))
              ((1000 + 900 * b.1) * G) ((1000 + 900 * (b.1 + 1)) * G) tgt).card : ℝ)
        ≤ ∑ d ∈ Finset.range 10,
            ((c10 tgt s : ℝ) *
              (((((evenT1Wits b s).getD d (0, 0)).1 - ((evenT1Wits b s).getD d (0, 0)).2 : ℕ) : ℝ) *
                (X : ℝ) / (110 * (10 ^ 8 : ℝ))) +
             (c10 tgt s : ℝ) * (10 ^ (h - 2) : ℝ) +
             (c10 tgt s : ℝ) * (10 * ((sq_hi : ℝ) / 110 + 1))) := Finset.sum_le_sum hstep
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div,
            ← Finset.sum_mul, ← Nat.cast_sum]
          simp only [Nat.cast_ofNat]
          ring
  -- Combine the 5 bounds using `ht0_sum` and `ht1_sum`!
  have hev_sum_r : ((((evenReWit b).1 - (evenReWit b).2 : ℕ) : ℝ) +
      (((evenT2Wit b s).1 - (evenT2Wit b s).2 : ℕ) : ℝ) +
      ((∑ d ∈ Finset.range 10, (((evenT0Wits b s).getD d (0, 0)).1 - ((evenT0Wits b s).getD d (0, 0)).2) : ℕ) : ℝ)) =
      ((evenEvSum b).get s : ℝ) := by exact_mod_cast ht0_sum
  have hod_sum_r : ((((evenRoWit b).1 - (evenRoWit b).2 : ℕ) : ℝ) +
      ((∑ d ∈ Finset.range 10, (((evenT1Wits b s).getD d (0, 0)).1 - ((evenT1Wits b s).getD d (0, 0)).2) : ℕ) : ℝ)) =
      ((evenOdSum b).get s : ℝ) := by exact_mod_cast ht1_sum
  have hc0 : (0 : ℝ) ≤ (c10 tgt s : ℝ) := by positivity
  have hce0 : (0 : ℝ) ≤ (c10 tgt s * c11Even tgt : ℝ) := by positivity
  have h11h : ((11 * (h - 1) : ℕ) : ℝ) ≤ 11 * (h : ℝ) := by
    have : 11 * (h - 1) ≤ 11 * h := by omega
    exact_mod_cast this
  have hsq1 : (0 : ℝ) ≤ (sq_hi : ℝ) / 110 + 1 := by positivity
  have hre_c : (c10 tgt s * c11Even tgt : ℝ) * ((evenRemPals (h - 2) s).card : ℝ) ≤
      (c10 tgt s * c11Even tgt : ℝ) * ((10 ^ (h - 2) : ℝ) / 9) :=
    mul_le_mul_of_nonneg_left hre_card hce0
  have ht2_c : (c10 tgt s * c11Even tgt : ℝ) * ((evenLead1Pals (h - 1) s).card : ℝ) ≤
      (c10 tgt s * c11Even tgt : ℝ) * (10 ^ (h - 2) : ℝ) :=
    mul_le_mul_of_nonneg_left ht2_card hce0
  have hro_c : (c10 tgt s : ℝ) * ((oddRemPals (h - 1) s).card : ℝ) ≤
      (c10 tgt s : ℝ) * ((10 ^ (h - 1) : ℝ) / 9) :=
    mul_le_mul_of_nonneg_left hro_card hc0
  have hro_e : (c10 tgt s : ℝ) * ((11 * (h - 1) : ℕ) : ℝ) * ((sq_hi : ℝ) / 110 + 1) ≤
      (c10 tgt s : ℝ) * (11 * (h : ℝ)) * ((sq_hi : ℝ) / 110 + 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h11h hc0) hsq1
  have hcomb_ev :
      (c10 tgt s * c11Even tgt : ℝ) * ((10 ^ (h - 2) : ℝ) / 9) +
      (c10 tgt s * c11Even tgt : ℝ) * (10 ^ (h - 2) : ℝ) +
      (c10 tgt s * c11Even tgt : ℝ) * (10 * (10 ^ (h - 2) : ℝ)) =
      (c10 tgt s * c11Even tgt : ℝ) * ((10 ^ (h - 2) : ℝ) * 10 / 9 + 10 * (10 ^ (h - 2) : ℝ)) := by ring
  have hcomb_od :
      (c10 tgt s : ℝ) * ((10 ^ (h - 1) : ℝ) / 9) +
      (c10 tgt s : ℝ) * (10 * (10 ^ (h - 2) : ℝ)) =
      (c10 tgt s : ℝ) * ((10 ^ (h - 1) : ℝ) / 9 + 10 * (10 ^ (h - 2) : ℝ)) := by ring
  have hcomb_err :
      (c10 tgt s : ℝ) * (11 * (h : ℝ)) * ((sq_hi : ℝ) / 110 + 1) +
      (c10 tgt s : ℝ) * (100 * ((sq_hi : ℝ) / 110 + 1)) =
      (c10 tgt s : ℝ) * ((100 + 11 * (h : ℝ)) * ((sq_hi : ℝ) / 110 + 1)) := by ring
  have hsum_even_main :
      (c10 tgt s * c11Even tgt : ℝ) * ((((evenReWit b).1 - (evenReWit b).2 : ℕ) : ℝ) * (X : ℝ) / (110 * (10 ^ 8 : ℝ))) +
      (c10 tgt s * c11Even tgt : ℝ) * ((((evenT2Wit b s).1 - (evenT2Wit b s).2 : ℕ) : ℝ) * (X : ℝ) / (110 * (10 ^ 8 : ℝ))) +
      (c10 tgt s * c11Even tgt : ℝ) * (((∑ d ∈ Finset.range 10, (((evenT0Wits b s).getD d (0, 0)).1 - ((evenT0Wits b s).getD d (0, 0)).2) : ℕ) : ℝ) * (X : ℝ) / (110 * (10 ^ 8 : ℝ))) =
      (c10 tgt s * c11Even tgt : ℝ) * (((evenEvSum b).get s : ℝ) * (X : ℝ) / (110 * (10 ^ 8 : ℝ))) := by
    rw [← hev_sum_r]; ring
  have hsum_odd_main :
      (c10 tgt s : ℝ) * ((((evenRoWit b).1 - (evenRoWit b).2 : ℕ) : ℝ) * (X : ℝ) / (110 * (10 ^ 8 : ℝ))) +
      (c10 tgt s : ℝ) * (((∑ d ∈ Finset.range 10, (((evenT1Wits b s).getD d (0, 0)).1 - ((evenT1Wits b s).getD d (0, 0)).2) : ℕ) : ℝ) * (X : ℝ) / (110 * (10 ^ 8 : ℝ))) =
      (c10 tgt s : ℝ) * (((evenOdSum b).get s : ℝ) * (X : ℝ) / (110 * (10 ^ 8 : ℝ))) := by
    rw [← hod_sum_r]; ring
  linarith

lemma shell_partition_even_cell (h : ℕ) (hh : 3 ≤ h) (b : Fin 10) (tgt : ℕ) (htgt : tgt < 110) :
    (((9000000 - cellOcc (evenEvSum b) (evenOdSum b) tgt : ℕ) : ℝ) * ((10 ^ (2 * h) : ℕ) : ℝ)) /
        (110 * (10 ^ 8 : ℝ)) ≤
      ((shellCellMiss (10 ^ (2 * h - 4)) b tgt).card : ℝ) + 1 +
      (∑ s ∈ Finset.Icc 1 9,
        ((c10 tgt s * c11Even tgt : ℝ) * ((10 ^ (h - 2) : ℝ) * 10 / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
         (c10 tgt s : ℝ) * ((10 ^ (h - 1) : ℝ) / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
         (c10 tgt s : ℝ) * ((100 + 11 * (h : ℝ)) * (((10 ^ h : ℕ) : ℝ) / 110 + 1)))) := by
  let X := 10 ^ (2 * h)
  let G := 10 ^ (2 * h - 4)
  let sq_hi := 10 ^ h
  let L := (1000 + 900 * b.1) * G
  let R := (1000 + 900 * (b.1 + 1)) * G
  have hLR : 1000 + 900 * b.1 ≤ 1000 + 900 * (b.1 + 1) := by omega
  have hX_eq : X = 10000 * G := by
    dsimp only [X, G]
    have hpow : 10 ^ (2 * h) = 10 ^ 4 * 10 ^ (2 * h - 4) := by
      rw [← pow_add]; exact congrArg (10 ^ ·) (by omega)
    have h104 : (10 ^ 4 : ℕ) = 10000 := by decide
    rw [hpow, h104]
  by_cases hocc_ge : 9000000 ≤ cellOcc (evenEvSum b) (evenOdSum b) tgt
  · have h0 : 9000000 - cellOcc (evenEvSum b) (evenOdSum b) tgt = 0 := by omega
    rw [h0, Nat.cast_zero, zero_mul, zero_div]
    have hsum0 : (0 : ℝ) ≤ ∑ s ∈ Finset.Icc 1 9,
        ((c10 tgt s * c11Even tgt : ℝ) * ((10 ^ (h - 2) : ℝ) * 10 / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
         (c10 tgt s : ℝ) * ((10 ^ (h - 1) : ℝ) / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
         (c10 tgt s : ℝ) * ((100 + 11 * (h : ℝ)) * ((sq_hi : ℝ) / 110 + 1))) :=
      Finset.sum_nonneg fun s _ => by positivity
    linarith [Nat.cast_nonneg (α := ℝ) (shellCellMiss G b tgt).card]
  · have hT_split := shellCell_card_split G b tgt
    have hTpos_le := even_Tpos_card_le h hh b tgt htgt
    have hbi := even_allPairs_card_le h L R tgt
    have hall_le : ((even_allPairs h L R tgt).card : ℝ) ≤
        (cellOcc (evenEvSum b) (evenOdSum b) tgt : ℝ) * (X : ℝ) / (110 * (10 ^ 8 : ℝ)) +
        ∑ s ∈ Finset.Icc 1 9,
          ((c10 tgt s * c11Even tgt : ℝ) * ((10 ^ (h - 2) : ℝ) * 10 / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
           (c10 tgt s : ℝ) * ((10 ^ (h - 1) : ℝ) / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
           (c10 tgt s : ℝ) * ((100 + 11 * (h : ℝ)) * ((sq_hi : ℝ) / 110 + 1))) := by
      rw [cellOcc_eq_sum]
      have hrhs_eq : (((∑ s ∈ Finset.Icc 1 9, c10 tgt s * ((evenEvSum b).get s * c11Even tgt + (evenOdSum b).get s) : ℕ) : ℝ) * (X : ℝ)) / (110 * (10 ^ 8 : ℝ)) +
          ∑ s ∈ Finset.Icc 1 9,
            ((c10 tgt s * c11Even tgt : ℝ) * ((10 ^ (h - 2) : ℝ) * 10 / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
             (c10 tgt s : ℝ) * ((10 ^ (h - 1) : ℝ) / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
             (c10 tgt s : ℝ) * ((100 + 11 * (h : ℝ)) * ((sq_hi : ℝ) / 110 + 1))) =
          ∑ s ∈ Finset.Icc 1 9,
            ((c10 tgt s * c11Even tgt : ℝ) * ((((evenEvSum b).get s : ℝ) * (X : ℝ)) / (110 * (10 ^ 8 : ℝ))) +
             (c10 tgt s : ℝ) * ((((evenOdSum b).get s : ℝ) * (X : ℝ)) / (110 * (10 ^ 8 : ℝ))) +
             (c10 tgt s * c11Even tgt : ℝ) * ((10 ^ (h - 2) : ℝ) * 10 / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
             (c10 tgt s : ℝ) * ((10 ^ (h - 1) : ℝ) / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
             (c10 tgt s : ℝ) * ((100 + 11 * (h : ℝ)) * ((sq_hi : ℝ) / 110 + 1))) := by
        push_cast
        rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hrhs_eq]
      refine le_trans hbi (Finset.sum_le_sum fun s hs => ?_)
      have ⟨hs1, hs9⟩ := Finset.mem_Icc.mp hs
      exact even_digit_s_bound h hh b tgt s hs1 hs9
    have hTge := sum_targets_band_ge L R tgt (Nat.mul_le_mul_right G hLR) htgt
    have hRL_eq : ((R - L : ℕ) : ℝ) / 110 = (9000000 : ℝ) * (X : ℝ) / (110 * (10 ^ 8 : ℝ)) := by
      have hadd : R = L + 900 * G := by dsimp only [L, R]; ring
      have hnat : R - L = 900 * G := by rw [hadd, Nat.add_sub_cancel_left]
      rw [hnat, hX_eq]; push_cast; ring
    have hsub_occ : ((9000000 - cellOcc (evenEvSum b) (evenOdSum b) tgt : ℕ) : ℝ) =
        (9000000 : ℝ) - (cellOcc (evenEvSum b) (evenOdSum b) tgt : ℝ) := by
      have hlt : cellOcc (evenEvSum b) (evenOdSum b) tgt ≤ 9000000 := by omega
      rw [Nat.cast_sub hlt, Nat.cast_ofNat]
    have hT_split_r : (((Finset.Ico L R).filter (fun n => n % 110 = tgt)).card : ℝ) =
        ((shellCellMiss G b tgt).card : ℝ) +
        ((@Finset.filter ℕ (fun n => ∃ k P : ℕ, IsPal P ∧ 1 ≤ P ∧ k ^ 2 + P = n)
          (Classical.decPred _) ((Finset.Ico L R).filter (fun n => n % 110 = tgt))).card : ℝ) := by
      exact_mod_cast hT_split
    have hTpos_r : ((@Finset.filter ℕ (fun n => ∃ k P : ℕ, IsPal P ∧ 1 ≤ P ∧ k ^ 2 + P = n)
          (Classical.decPred _) ((Finset.Ico L R).filter (fun n => n % 110 = tgt))).card : ℝ) ≤
        ((even_allPairs h L R tgt).card : ℝ) := by exact_mod_cast hTpos_le
    rw [hsub_occ, sub_mul, sub_div]
    linarith

/-- Master 10-band × 110-residue partition bound for every even digit length `D = 2h` (`h ≥ 3`). -/
theorem shell_partition_even (h : ℕ) (hh : 3 ≤ h) :
    (1132240060 : ℝ) / (99 * (10 ^ 8 : ℝ)) -
      ((1100 + (10 ^ h : ℝ) + 1 + 1100 * (2 * (10 ^ h : ℝ)) +
        10 * (900 + 99 * (h : ℝ)) * ((10 ^ h : ℝ) + 110)) /
       (9 * (10 ^ (2 * h - 1) : ℝ)))
      ≤ digitShare (2 * h) := by
  classical
  let X := 10 ^ (2 * h)
  let G := 10 ^ (2 * h - 4)
  let sq_hi := 10 ^ h
  let shellPosMiss := @Finset.filter ℕ NotPosRep (Classical.decPred _)
    (Finset.Ico (10 ^ (2 * h - 1)) X)
  let shellEMiss := @Finset.filter ℕ InE (Classical.decPred _)
    (Finset.Ico (10 ^ (2 * h - 1)) X)
  have hGpos : 0 < G := by dsimp only [G]; positivity
  have hX_eq : X = 10000 * G := by
    dsimp only [X, G]
    have hpow : 10 ^ (2 * h) = 10 ^ 4 * 10 ^ (2 * h - 4) := by
      rw [← pow_add]; exact congrArg (10 ^ ·) (by omega)
    have h104 : (10 ^ 4 : ℕ) = 10000 := by decide
    rw [hpow, h104]
  have hG1000 : 1000 * G = 10 ^ (2 * h - 1) := by
    dsimp only [G]
    have h103 : (10 ^ 3 : ℕ) = 1000 := by decide
    rw [← h103, ← pow_add]; exact congrArg (10 ^ ·) (by omega)
  have hsq_eq : X = sq_hi ^ 2 := by
    dsimp only [X, sq_hi]; rw [← pow_mul, mul_comm]
  have hcells_sum : ∑ b : Fin 10, ∑ tgt ∈ Finset.range 110, (shellCellMiss G b tgt).card = shellPosMiss.card :=
    shellCellMiss_sum_eq (2 * h) G hGpos hG1000 hX_eq
  have hPosMiss_le : shellPosMiss.card ≤ shellEMiss.card + (sq_hi + 1) :=
    shellPosMiss_card_le (2 * h) sq_hi (le_of_eq hsq_eq)
  -- Sum `shell_partition_even_cell` over all 10 bands `b` and 110 targets `tgt`!
  let F (tgt : ℕ) : ℝ :=
    ∑ s ∈ Finset.Icc 1 9,
      ((c10 tgt s * c11Even tgt : ℝ) * ((10 ^ (h - 2) : ℝ) * 10 / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
       (c10 tgt s : ℝ) * ((10 ^ (h - 1) : ℝ) / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
       (c10 tgt s : ℝ) * ((100 + 11 * (h : ℝ)) * ((sq_hi : ℝ) / 110 + 1)))
  have hsum_all :
      (((∑ b : Fin 10, bandMiss (evenEvSum b) (evenOdSum b) : ℕ) : ℝ) * (X : ℝ)) / (110 * (10 ^ 8 : ℝ)) ≤
        (shellPosMiss.card : ℝ) + 1100 + 1100 * (2 * (10 ^ h : ℝ)) +
        10 * (900 + 99 * (h : ℝ)) * ((10 ^ h : ℝ) + 110) := by
    have hL_eq :
        (((∑ b : Fin 10, bandMiss (evenEvSum b) (evenOdSum b) : ℕ) : ℝ) * (X : ℝ)) / (110 * (10 ^ 8 : ℝ)) =
        ∑ b : Fin 10, ∑ tgt ∈ Finset.range 110,
          (((9000000 - cellOcc (evenEvSum b) (evenOdSum b) tgt : ℕ) : ℝ) * (X : ℝ)) / (110 * (10 ^ 8 : ℝ)) := by
      simp_rw [bandMiss_eq_sum]
      push_cast
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul, Finset.sum_div]
    have hinner : ∀ b : Fin 10,
        ∑ tgt ∈ Finset.range 110, (((shellCellMiss G b tgt).card : ℝ) + 1 + F tgt) =
          (∑ tgt ∈ Finset.range 110, ((shellCellMiss G b tgt).card : ℝ)) +
          (∑ _tgt ∈ Finset.range 110, (1 : ℝ)) +
          (∑ tgt ∈ Finset.range 110, F tgt) := fun _ => by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hF_sum : ∑ tgt ∈ Finset.range 110, F tgt =
        ∑ _s ∈ Finset.Icc 1 9,
          ((110 : ℝ) * ((10 ^ (h - 2) : ℝ) * 10 / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
           (110 : ℝ) * ((10 ^ (h - 1) : ℝ) / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
           (110 : ℝ) * ((100 + 11 * (h : ℝ)) * ((sq_hi : ℝ) / 110 + 1))) := by
      dsimp only [F]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs10 : s < 10 := by have := (Finset.mem_Icc.mp hs).2; omega
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        ← Finset.sum_mul]
      have hs1 : (∑ tgt ∈ Finset.range 110, (c10 tgt s * c11Even tgt : ℝ)) = 110 := by
        exact_mod_cast sum_c10_c11Even_mod110 s hs10
      have hs2 : (∑ tgt ∈ Finset.range 110, (c10 tgt s : ℝ)) = 110 := by
        exact_mod_cast sum_c10_mod110 s hs10
      rw [hs1, hs2]
    rw [hL_eq]
    calc ∑ b : Fin 10, ∑ tgt ∈ Finset.range 110,
            (((9000000 - cellOcc (evenEvSum b) (evenOdSum b) tgt : ℕ) : ℝ) * (X : ℝ)) / (110 * (10 ^ 8 : ℝ))
        ≤ ∑ b : Fin 10, ∑ tgt ∈ Finset.range 110,
            (((shellCellMiss G b tgt).card : ℝ) + 1 + F tgt) :=
          Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun tgt ht =>
            shell_partition_even_cell h hh b tgt (Finset.mem_range.mp ht)
      _ = (shellPosMiss.card : ℝ) + 1100 +
          ∑ _b : Fin 10, ∑ _s ∈ Finset.Icc 1 9,
            ((110 : ℝ) * ((10 ^ (h - 2) : ℝ) * 10 / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
             (110 : ℝ) * ((10 ^ (h - 1) : ℝ) / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
             (110 : ℝ) * ((100 + 11 * (h : ℝ)) * ((sq_hi : ℝ) / 110 + 1))) := by
          simp_rw [hinner]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          have h1 : (∑ b : Fin 10, ∑ tgt ∈ Finset.range 110, ((shellCellMiss G b tgt).card : ℝ)) =
              (shellPosMiss.card : ℝ) := by exact_mod_cast hcells_sum
          have h2 : (∑ _b : Fin 10, ∑ _tgt ∈ Finset.range 110, (1 : ℝ)) = 1100 := by
            simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]; norm_num
          simp_rw [hF_sum]
          rw [h1, h2]
      _ = (shellPosMiss.card : ℝ) + 1100 + 1100 * (2 * (10 ^ h : ℝ)) +
          10 * (900 + 99 * (h : ℝ)) * ((10 ^ h : ℝ) + 110) := by
          have h9 : (Finset.Icc 1 9).card = 9 := by decide
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Finset.sum_const, h9, nsmul_eq_mul]
          have hpow1 : (10 ^ (h - 1) : ℝ) = 10 * (10 ^ (h - 2) : ℝ) := by
            have : 10 ^ (h - 1) = 10 * 10 ^ (h - 2) := by
              rw [← pow_succ']; exact congrArg (10 ^ ·) (by omega)
            exact_mod_cast this
          have hpow0 : (10 ^ h : ℝ) = 100 * (10 ^ (h - 2) : ℝ) := by
            have : 10 ^ h = 10 ^ 2 * 10 ^ (h - 2) := by
              rw [← pow_add]; exact congrArg (10 ^ ·) (by omega)
            have hr : (10 ^ h : ℝ) = (10 ^ 2 : ℝ) * (10 ^ (h - 2) : ℝ) := by exact_mod_cast this
            linarith
          have hsq_r : (sq_hi : ℝ) = (10 ^ h : ℝ) := by dsimp only [sq_hi]; push_cast; rfl
          rw [hsq_r, hpow1, hpow0]
          simp only [Nat.cast_ofNat]
          ring
  rw [even_total_miss] at hsum_all
  have hPos_r : (shellPosMiss.card : ℝ) ≤ (shellEMiss.card : ℝ) + (10 ^ h : ℝ) + 1 := by
    have hr : (shellPosMiss.card : ℝ) ≤ (shellEMiss.card : ℝ) + ((10 ^ h : ℝ) + 1) := by
      exact_mod_cast hPosMiss_le
    linarith
  -- Divide by `9 * 10^(2h - 1)` = `(9/10) * X`!
  rw [digitShare]
  have hden_pos : (0 : ℝ) < (9 * (10 ^ (2 * h - 1) : ℝ)) := by positivity
  have hden_eq : ((9 * 10 ^ (2 * h - 1) : ℕ) : ℝ) = 9 * (10 ^ (2 * h - 1) : ℝ) := by push_cast; rfl
  have hX_den : (X : ℝ) = 10 * (10 ^ (2 * h - 1) : ℝ) := by
    have : X = 10 * 10 ^ (2 * h - 1) := by
      dsimp only [X]; rw [← pow_succ']; exact congrArg (10 ^ ·) (by omega)
    exact_mod_cast this
  have hshell_eq : ((@Finset.filter ℕ InE (Classical.decPred _)
      (Finset.Ico (10 ^ (2 * h - 1)) (10 ^ (2 * h)))).card : ℝ) = (shellEMiss.card : ℝ) := rfl
  rw [hden_eq, hshell_eq, le_div_iff₀ hden_pos]
  have hmain_eq :
      ((1132240060 : ℝ) / (99 * (10 ^ 8 : ℝ))) * (9 * (10 ^ (2 * h - 1) : ℝ)) =
        ((1132240060 : ℕ) : ℝ) * (X : ℝ) / (110 * (10 ^ 8 : ℝ)) := by
    rw [hX_den]; push_cast; ring
  have herr_mul :
      ((1100 + (10 ^ h : ℝ) + 1 + 1100 * (2 * (10 ^ h : ℝ)) +
        10 * (900 + 99 * (h : ℝ)) * ((10 ^ h : ℝ) + 110)) /
       (9 * (10 ^ (2 * h - 1) : ℝ))) * (9 * (10 ^ (2 * h - 1) : ℝ)) =
      1100 + (10 ^ h : ℝ) + 1 + 1100 * (2 * (10 ^ h : ℝ)) +
        10 * (900 + 99 * (h : ℝ)) * ((10 ^ h : ℝ) + 110) :=
    div_mul_cancel₀ _ (ne_of_gt hden_pos)
  rw [sub_mul, hmain_eq, herr_mul]
  linarith

/-! #### Odd-shell (`D = 2h + 1`) helper lemmas -/

lemma scale_odd_hm1 (h : ℕ) (hh : 3 ≤ h) :
    ((10 ^ 8 : ℝ) * (10 ^ (h - 1) : ℝ)) ^ 2 * ((10 ^ (2 * h - 3) : ℕ) : ℝ) =
      (((1000000000 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) * ((10 ^ (2 * h + 1) : ℕ) : ℝ) ^ 2 := by
  have hnat : (10 ^ 8 * 10 ^ (h - 1)) ^ 2 * 10 ^ (2 * h - 3) =
      1000000000 * (10 ^ (2 * h + 1)) ^ 2 := by
    have h1 : (10 ^ 8 * 10 ^ (h - 1)) ^ 2 * 10 ^ (2 * h - 3) =
        10 ^ (16 + 2 * (h - 1) + (2 * h - 3)) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      exact congrArg (10 ^ ·) (by omega)
    have h2 : 1000000000 * (10 ^ (2 * h + 1)) ^ 2 = 10 ^ (9 + 2 * (2 * h + 1)) := by
      have h109 : (1000000000 : ℕ) = 10 ^ 9 := by decide
      rw [h109, ← pow_mul, ← pow_add]
      exact congrArg (10 ^ ·) (by ring)
    rw [h1, h2]
    exact congrArg (10 ^ ·) (by omega)
  have hreal : (((10 ^ 8 * 10 ^ (h - 1) : ℕ) : ℝ)) ^ 2 * ((10 ^ (2 * h - 3) : ℕ) : ℝ) =
      ((1000000000 : ℕ) : ℝ) * ((10 ^ (2 * h + 1) : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hnat
  push_cast at hreal ⊢
  linarith

lemma scale_odd_hm2 (h : ℕ) (hh : 3 ≤ h) :
    ((10 ^ 8 : ℝ) * (10 ^ (h - 2) : ℝ)) ^ 2 * ((10 ^ (2 * h - 3) : ℕ) : ℝ) =
      (((10000000 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) * ((10 ^ (2 * h + 1) : ℕ) : ℝ) ^ 2 := by
  have h10 : (10 ^ (h - 1) : ℝ) = 10 * (10 ^ (h - 2) : ℝ) := by
    have : 10 ^ (h - 1) = 10 * 10 ^ (h - 2) := by
      rw [← pow_succ']
      exact congrArg (10 ^ ·) (by omega)
    exact_mod_cast this
  have h1 := scale_odd_hm1 h hh
  rw [h10] at h1
  have hring : ((10 ^ 8 : ℝ) * (10 * (10 ^ (h - 2) : ℝ))) ^ 2 * ((10 ^ (2 * h - 3) : ℕ) : ℝ) =
      100 * (((10 ^ 8 : ℝ) * (10 ^ (h - 2) : ℝ)) ^ 2 * ((10 ^ (2 * h - 3) : ℕ) : ℝ)) := by ring
  rw [hring] at h1
  push_cast at h1 ⊢
  linarith

lemma scale_odd_rem (h : ℕ) (hh : 3 ≤ h) :
    ((10 ^ 8 : ℝ) * ((10 ^ (h - 1) : ℝ) / 9)) ^ 2 * ((10 ^ (2 * h - 3) : ℕ) : ℝ) =
      (((1000000000 : ℕ) : ℝ) / ((81 : ℕ) : ℝ)) * ((10 ^ (2 * h + 1) : ℕ) : ℝ) ^ 2 := by
  have h1 := scale_odd_hm1 h hh
  have hring : ((10 ^ 8 : ℝ) * ((10 ^ (h - 1) : ℝ) / 9)) ^ 2 * ((10 ^ (2 * h - 3) : ℕ) : ℝ) =
      (((10 ^ 8 : ℝ) * (10 ^ (h - 1) : ℝ)) ^ 2 * ((10 ^ (2 * h - 3) : ℕ) : ℝ)) / 81 := by ring
  rw [hring, h1]
  push_cast
  ring

noncomputable def odd_allPairs (h L R tgt : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc 1 9).biUnion fun s =>
    bandPairs (evenRemPals (h - 1) s) L R tgt ∪
    ((Finset.range 10).biUnion fun d => bandPairs (evenPrefix2Pals h (10 * s + d)) L R tgt) ∪
    bandPairs (oddRemPals (h - 1) s) L R tgt ∪
    bandPairs (oddLeadPals (h - 1) {s}) L R tgt ∪
    ((Finset.range 10).biUnion fun d =>
      bandPairs (fixedPrefixPals h 2 (pref2 (10 * s + d))) L R tgt)

lemma odd_allPairs_card_le (h L R tgt : ℕ) :
    ((odd_allPairs h L R tgt).card : ℝ) ≤ ∑ s ∈ Finset.Icc 1 9,
      (((bandPairs (evenRemPals (h - 1) s) L R tgt).card : ℝ) +
       (∑ d ∈ Finset.range 10, ((bandPairs (evenPrefix2Pals h (10 * s + d)) L R tgt).card : ℝ)) +
       ((bandPairs (oddRemPals (h - 1) s) L R tgt).card : ℝ) +
       ((bandPairs (oddLeadPals (h - 1) {s}) L R tgt).card : ℝ) +
       (∑ d ∈ Finset.range 10, ((bandPairs (fixedPrefixPals h 2 (pref2 (10 * s + d))) L R tgt).card : ℝ))) := by
  have h1 : (odd_allPairs h L R tgt).card ≤ ∑ s ∈ Finset.Icc 1 9,
      ((bandPairs (evenRemPals (h - 1) s) L R tgt).card +
       (∑ d ∈ Finset.range 10, (bandPairs (evenPrefix2Pals h (10 * s + d)) L R tgt).card) +
       (bandPairs (oddRemPals (h - 1) s) L R tgt).card +
       (bandPairs (oddLeadPals (h - 1) {s}) L R tgt).card +
       (∑ d ∈ Finset.range 10, (bandPairs (fixedPrefixPals h 2 (pref2 (10 * s + d))) L R tgt).card)) := by
    rw [odd_allPairs]
    refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun s _ => ?_)
    have u1 := Finset.card_union_le
      (bandPairs (evenRemPals (h - 1) s) L R tgt ∪
        ((Finset.range 10).biUnion fun d => bandPairs (evenPrefix2Pals h (10 * s + d)) L R tgt) ∪
        bandPairs (oddRemPals (h - 1) s) L R tgt ∪
        bandPairs (oddLeadPals (h - 1) {s}) L R tgt)
      ((Finset.range 10).biUnion fun d => bandPairs (fixedPrefixPals h 2 (pref2 (10 * s + d))) L R tgt)
    have u2 := Finset.card_union_le
      (bandPairs (evenRemPals (h - 1) s) L R tgt ∪
        ((Finset.range 10).biUnion fun d => bandPairs (evenPrefix2Pals h (10 * s + d)) L R tgt) ∪
        bandPairs (oddRemPals (h - 1) s) L R tgt)
      (bandPairs (oddLeadPals (h - 1) {s}) L R tgt)
    have u3 := Finset.card_union_le
      (bandPairs (evenRemPals (h - 1) s) L R tgt ∪
        ((Finset.range 10).biUnion fun d => bandPairs (evenPrefix2Pals h (10 * s + d)) L R tgt))
      (bandPairs (oddRemPals (h - 1) s) L R tgt)
    have u4 := Finset.card_union_le
      (bandPairs (evenRemPals (h - 1) s) L R tgt)
      ((Finset.range 10).biUnion fun d => bandPairs (evenPrefix2Pals h (10 * s + d)) L R tgt)
    have b1 : ((Finset.range 10).biUnion fun d => bandPairs (evenPrefix2Pals h (10 * s + d)) L R tgt).card ≤
        ∑ d ∈ Finset.range 10, (bandPairs (evenPrefix2Pals h (10 * s + d)) L R tgt).card :=
      Finset.card_biUnion_le
    have b2 : ((Finset.range 10).biUnion fun d => bandPairs (fixedPrefixPals h 2 (pref2 (10 * s + d))) L R tgt).card ≤
        ∑ d ∈ Finset.range 10, (bandPairs (fixedPrefixPals h 2 (pref2 (10 * s + d))) L R tgt).card :=
      Finset.card_biUnion_le
    omega
  exact_mod_cast h1

lemma odd_Tpos_card_le (h : ℕ) (hh : 3 ≤ h) (b : Fin 10) (tgt : ℕ) (htgt : tgt < 110) :
    (@Finset.filter ℕ (fun n => ∃ k P : ℕ, IsPal P ∧ 1 ≤ P ∧ k ^ 2 + P = n)
        (Classical.decPred _)
        ((Finset.Ico ((1000 + 900 * b.1) * 10 ^ (2 * h - 3))
          ((1000 + 900 * (b.1 + 1)) * 10 ^ (2 * h - 3))).filter (fun n => n % 110 = tgt))).card ≤
      (odd_allPairs h ((1000 + 900 * b.1) * 10 ^ (2 * h - 3))
        ((1000 + 900 * (b.1 + 1)) * 10 ^ (2 * h - 3)) tgt).card := by
  classical
  let X := 10 ^ (2 * h + 1)
  let G := 10 ^ (2 * h - 3)
  let L := (1000 + 900 * b.1) * G
  let R := (1000 + 900 * (b.1 + 1)) * G
  let Tpos := @Finset.filter ℕ (fun n => ∃ k P : ℕ, IsPal P ∧ 1 ≤ P ∧ k ^ 2 + P = n)
    (Classical.decPred _) ((Finset.Ico L R).filter (fun n => n % 110 = tgt))
  have hX_eq : X = 10000 * G := by
    dsimp only [X, G]
    have hpow : 10 ^ (2 * h + 1) = 10 ^ 4 * 10 ^ (2 * h - 3) := by
      rw [← pow_add]; exact congrArg (10 ^ ·) (by omega)
    have h104 : (10 ^ 4 : ℕ) = 10000 := by decide
    rw [hpow, h104]
  have hR_le_X : R ≤ X := by
    dsimp only [R]; rw [hX_eq]; have := b.2; exact Nat.mul_le_mul_right G (by omega)
  have hex : ∀ n ∈ Tpos, ∃ p ∈ odd_allPairs h L R tgt, p.2 ^ 2 + p.1 = n := by
    intro n hn
    simp only [Tpos, Finset.mem_filter, Finset.mem_Ico] at hn
    rcases hn with ⟨⟨⟨hlo, hhi⟩, hmod⟩, k, P, hP, hP1, hsum⟩
    have hP_lt_R : P < R := by omega
    have hP_lt_X : P < X := lt_of_lt_of_le hP_lt_R hR_le_X
    have hk_lt_R : k < R := by
      have : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_self k
      omega
    have hk_root : k ∈ bandRoots L R tgt P := by
      simp only [bandRoots, Finset.mem_filter, Finset.mem_range]
      refine ⟨hk_lt_R, by omega, by omega, ?_⟩
      rw [hsum, hmod, Nat.mod_eq_of_lt htgt]
    let lenP := (Nat.digits 10 P).length
    have hlen_le : lenP ≤ 2 * h + 1 := (Nat.digits_length_le_iff (by decide : 1 < 10) P).mpr hP_lt_X
    have hlen_pos : 1 ≤ lenP := by
      have : Nat.digits 10 P ≠ [] := (Nat.digits_ne_nil_iff_ne_zero).mpr (by omega)
      exact List.length_pos_iff.mpr this
    have hP_lo : 10 ^ (lenP - 1) ≤ P :=
      (Nat.lt_digits_length_iff (by decide : 1 < 10) P).mp (by omega)
    have hP_hi : P < 10 ^ lenP :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) P).mp le_rfl
    let s := P % 10
    have hs_eq : P / 10 ^ (lenP - 1) = s := pal_mod10_eq_top_digit lenP P hlen_pos hP_lo hP_hi hP
    have hs1 : 1 ≤ s := by
      have : 1 ≤ P / 10 ^ (lenP - 1) := Nat.div_pos hP_lo (by positivity)
      omega
    have hs9 : s ≤ 9 := by have := Nat.mod_lt P (by decide : 0 < 10); omega
    have hs_mem : s ∈ Finset.Icc 1 9 := Finset.mem_Icc.mpr ⟨hs1, hs9⟩
    refine ⟨⟨P, k⟩, ?_, hsum⟩
    rw [odd_allPairs, Finset.mem_biUnion]
    refine ⟨s, hs_mem, ?_⟩
    simp only [Finset.mem_union]
    by_cases hL0 : lenP = 2 * h + 1
    · right
      rw [Finset.mem_biUnion]
      let a := P / 10 ^ (2 * h - 1)
      have ha_div : a / 10 = s := by
        have h1 : P / 10 ^ (2 * h - 1) / 10 = P / 10 ^ (lenP - 1) := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ]
          exact congrArg (P / 10 ^ ·) (by omega)
        rw [h1]; exact hs_eq
      have hd_lt : a % 10 < 10 := Nat.mod_lt a (by decide)
      have ha_eq : 10 * s + a % 10 = a := by omega
      refine ⟨a % 10, Finset.mem_range.mpr hd_lt, ?_⟩
      rw [ha_eq, bandPairs, Finset.mem_sigma]
      refine ⟨?_, hk_root⟩
      have hlo0 : 10 ^ (2 * h) ≤ P := by
        have : 2 * h = lenP - 1 := by omega
        rw [this]; exact hP_lo
      have hhi0 : P < 10 ^ (2 * h + 1) := by rw [← hL0]; exact hP_hi
      exact mem_fixedPrefix2_of_pal h P (by omega) hlo0 hhi0 hP
    · by_cases hL1 : lenP = 2 * h
      · left; left; left; right
        rw [Finset.mem_biUnion]
        let a := P / 10 ^ (2 * h - 2)
        have ha_div : a / 10 = s := by
          have h1 : P / 10 ^ (2 * h - 2) / 10 = P / 10 ^ (lenP - 1) := by
            rw [Nat.div_div_eq_div_mul, ← pow_succ]
            exact congrArg (P / 10 ^ ·) (by omega)
          rw [h1]; exact hs_eq
        have hd_lt : a % 10 < 10 := Nat.mod_lt a (by decide)
        have ha_eq : 10 * s + a % 10 = a := by omega
        refine ⟨a % 10, Finset.mem_range.mpr hd_lt, ?_⟩
        rw [ha_eq, bandPairs, Finset.mem_sigma]
        refine ⟨?_, hk_root⟩
        simp only [evenPrefix2Pals, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨hL1 ▸ hP_lo, hL1 ▸ hP_hi⟩, hP, rfl⟩
      · by_cases hL2 : lenP = 2 * h - 1
        · left; right
          rw [bandPairs, Finset.mem_sigma]
          refine ⟨?_, hk_root⟩
          simp only [oddLeadPals, Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
          have h1 : 2 * (h - 1) = lenP - 1 := by omega
          have h2 : 2 * (h - 1) + 1 = lenP := by omega
          exact ⟨⟨h1 ▸ hP_lo, h2 ▸ hP_hi⟩, hP, rfl⟩
        · rcases Nat.even_or_odd lenP with ⟨m, hm⟩ | ⟨j, hj⟩
          · left; left; left; left
            rw [bandPairs, Finset.mem_sigma]
            refine ⟨?_, hk_root⟩
            rw [evenRemPals, Finset.mem_biUnion]
            refine ⟨m - 1, Finset.mem_range.mpr (by omega), ?_⟩
            simp only [evenLead1Pals, Finset.mem_filter, Finset.mem_Ico]
            have h1 : 2 * (m - 1 + 1) - 1 = lenP - 1 := by omega
            have h2 : 2 * (m - 1 + 1) = lenP := by omega
            exact ⟨⟨h1 ▸ hP_lo, h2 ▸ hP_hi⟩, hP, rfl⟩
          · left; left; right
            rw [bandPairs, Finset.mem_sigma]
            refine ⟨?_, hk_root⟩
            rw [oddRemPals, Finset.mem_biUnion]
            refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
            simp only [oddLeadPals, Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
            have h1 : 2 * j = lenP - 1 := by omega
            have h2 : 2 * j + 1 = lenP := by omega
            exact ⟨⟨h1 ▸ hP_lo, h2 ▸ hP_hi⟩, hP, rfl⟩
  choose f hf_mem hf_eq using hex
  change Tpos.card ≤ (odd_allPairs h L R tgt).card
  exact Finset.card_le_card_of_injOn (fun n => if hn : n ∈ Tpos then f n hn else ⟨0, 0⟩)
    (fun n hn => by
      have hn' := Finset.mem_coe.mp hn
      simp only [hn', ↓reduceDIte]; exact Finset.mem_coe.mpr (hf_mem n hn'))
    (fun n₁ h₁ n₂ h₂ heq => by
      have h₁' := Finset.mem_coe.mp h₁
      have h₂' := Finset.mem_coe.mp h₂
      simp only [h₁', h₂', ↓reduceDIte] at heq
      rw [← hf_eq n₁ h₁', ← hf_eq n₂ h₂', heq])

lemma odd_digit_s_bound (h : ℕ) (hh : 3 ≤ h) (b : Fin 10) (tgt s : ℕ)
    (hs1 : 1 ≤ s) (hs9 : s ≤ 9) :
    ((bandPairs (evenRemPals (h - 1) s) ((1000 + 900 * b.1) * 10 ^ (2 * h - 3))
        ((1000 + 900 * (b.1 + 1)) * 10 ^ (2 * h - 3)) tgt).card : ℝ) +
    (∑ d ∈ Finset.range 10, ((bandPairs (evenPrefix2Pals h (10 * s + d))
        ((1000 + 900 * b.1) * 10 ^ (2 * h - 3))
        ((1000 + 900 * (b.1 + 1)) * 10 ^ (2 * h - 3)) tgt).card : ℝ)) +
    ((bandPairs (oddRemPals (h - 1) s) ((1000 + 900 * b.1) * 10 ^ (2 * h - 3))
        ((1000 + 900 * (b.1 + 1)) * 10 ^ (2 * h - 3)) tgt).card : ℝ) +
    ((bandPairs (oddLeadPals (h - 1) {s}) ((1000 + 900 * b.1) * 10 ^ (2 * h - 3))
        ((1000 + 900 * (b.1 + 1)) * 10 ^ (2 * h - 3)) tgt).card : ℝ) +
    (∑ d ∈ Finset.range 10, ((bandPairs (fixedPrefixPals h 2 (pref2 (10 * s + d)))
        ((1000 + 900 * b.1) * 10 ^ (2 * h - 3))
        ((1000 + 900 * (b.1 + 1)) * 10 ^ (2 * h - 3)) tgt).card : ℝ)) ≤
      (c10 tgt s * c11Even tgt : ℝ) *
        ((((oddEvSum b).get s : ℝ) * ((10 ^ (2 * h + 1) : ℕ) : ℝ)) / (110 * (10 ^ 8 : ℝ))) +
      (c10 tgt s : ℝ) *
        ((((oddOdSum b).get s : ℝ) * ((10 ^ (2 * h + 1) : ℕ) : ℝ)) / (110 * (10 ^ 8 : ℝ))) +
      (c10 tgt s * c11Even tgt : ℝ) * ((10 ^ (h - 1) : ℝ) / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
      (c10 tgt s : ℝ) * ((10 ^ (h - 1) : ℝ) * 10 / 9 + 10 * (10 ^ (h - 1) : ℝ)) +
      (c10 tgt s : ℝ) * ((111 + 11 * (h : ℝ)) * (((4 * 10 ^ h : ℕ) : ℝ) / 110 + 1)) := by
  let X := 10 ^ (2 * h + 1)
  let G := 10 ^ (2 * h - 3)
  let sq_hi := 4 * 10 ^ h
  have hX_eq : X = 10000 * G := by
    dsimp only [X, G]
    have hpow : 10 ^ (2 * h + 1) = 10 ^ 4 * 10 ^ (2 * h - 3) := by
      rw [← pow_add]; exact congrArg (10 ^ ·) (by omega)
    have h104 : (10 ^ 4 : ℕ) = 10000 := by decide
    rw [hpow, h104]
  have hG10 : 10 * G = 10 ^ (2 * h - 2) := by
    dsimp only [G]; rw [← pow_succ']; exact congrArg (10 ^ ·) (by omega)
  have hG100 : 100 * G = 10 ^ (2 * h - 1) := by
    dsimp only [G]
    have h102 : (10 ^ 2 : ℕ) = 100 := by decide
    rw [← h102, ← pow_add]; exact congrArg (10 ^ ·) (by omega)
  have hsq_le : X ≤ sq_hi ^ 2 := by
    dsimp only [X, sq_hi]
    have : (4 * 10 ^ h) ^ 2 = 16 * 10 ^ (2 * h) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm h 2]; norm_num
    rw [this, pow_succ, mul_comm]
    exact Nat.mul_le_mul_right _ (by decide)
  have hLR : 1000 + 900 * b.1 ≤ 1000 + 900 * (b.1 + 1) := by omega
  have hR_le_sq : (1000 + 900 * (b.1 + 1)) * G ≤ sq_hi ^ 2 := by
    have hRX : (1000 + 900 * (b.1 + 1)) * G ≤ X := by
      rw [hX_eq]; have := b.2; exact Nat.mul_le_mul_right G (by omega)
    exact le_trans hRX hsq_le
  have ⟨ht0_val, ht0_sum⟩ := odd_t0_sound b s hs1 hs9
  have ⟨ht1_val, ht1_sum⟩ := odd_t1_sound b s hs1 hs9
  -- 1. `evenRemPals (h - 1) s`
  have hre_card : ((evenRemPals (h - 1) s).card : ℝ) ≤ (10 ^ (h - 1) : ℝ) / 9 := by
    have := card_evenRemPals_le (h - 1) s
    have hr : (9 : ℝ) * ((evenRemPals (h - 1) s).card : ℝ) ≤ (10 ^ (h - 1) : ℝ) := by exact_mod_cast this
    linarith
  have hre_le := bandPairs_even_le (evenRemPals (h - 1) s) s 1000000000 81
    (1000 + 900 * b.1) (1000 + 900 * (b.1 + 1)) 0 10 (oddReWit b).1 (oddReWit b).2 G X tgt
    ((10 ^ (h - 1) : ℝ) / 9) hLR (odd_re_valid b) (by decide) (by positivity) hre_card (scale_odd_rem h hh)
    (fun P hP => by
      rw [evenRemPals, Finset.mem_biUnion] at hP
      rcases hP with ⟨k, hk, hPk⟩
      simp only [evenLead1Pals, Finset.mem_filter, Finset.mem_Ico] at hPk
      have hlen := pal_digits_length_of_Ico (2 * (k + 1)) P (by omega) hPk.1.1 hPk.1.2
      have hdvd := lemma1_1_even_pal_dvd_11 P hPk.2.1 ⟨k + 1, by omega⟩
      have hlt : P < 10 * G := by
        rw [hG10]
        have hk' := Finset.mem_range.mp hk
        exact lt_of_lt_of_le hPk.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
      exact ⟨hPk.2.2, hdvd, by rw [zero_mul]; exact Nat.zero_le P, le_of_lt hlt⟩)
  -- 2. `evenPrefix2Pals h (10 * s + d)` for `d < 10` (`t = 1` for odd `D`)
  have ht1_le : ∑ d ∈ Finset.range 10,
        ((bandPairs (evenPrefix2Pals h (10 * s + d)) ((1000 + 900 * b.1) * G)
          ((1000 + 900 * (b.1 + 1)) * G) tgt).card : ℝ) ≤
      (c10 tgt s * c11Even tgt : ℝ) *
        (((∑ d ∈ Finset.range 10, (((oddT1Wits b s).getD d (0, 0)).1 - ((oddT1Wits b s).getD d (0, 0)).2) : ℕ) : ℝ) *
          (X : ℝ) / (110 * (10 ^ 8 : ℝ))) +
      (c10 tgt s * c11Even tgt : ℝ) * (10 * (10 ^ (h - 2) : ℝ)) := by
    have hstep : ∀ d ∈ Finset.range 10,
        ((bandPairs (evenPrefix2Pals h (10 * s + d)) ((1000 + 900 * b.1) * G)
          ((1000 + 900 * (b.1 + 1)) * G) tgt).card : ℝ) ≤
          (c10 tgt s * c11Even tgt : ℝ) *
            (((((oddT1Wits b s).getD d (0, 0)).1 - ((oddT1Wits b s).getD d (0, 0)).2 : ℕ) : ℝ) *
              (X : ℝ) / (110 * (10 ^ 8 : ℝ))) +
          (c10 tgt s * c11Even tgt : ℝ) * (10 ^ (h - 2) : ℝ) := by
      intro d hd
      have hd10 := Finset.mem_range.mp hd
      have hc_le : ((evenPrefix2Pals h (10 * s + d)).card : ℝ) ≤ (10 ^ (h - 2) : ℝ) := by
        exact_mod_cast card_evenPrefix2Pals_le h (10 * s + d) (by omega)
      have hb := bandPairs_even_le (evenPrefix2Pals h (10 * s + d)) s 10000000 1
        (1000 + 900 * b.1) (1000 + 900 * (b.1 + 1)) (10 * (10 * s + d)) (10 * (10 * s + d + 1))
        ((oddT1Wits b s).getD d (0, 0)).1 ((oddT1Wits b s).getD d (0, 0)).2 G X tgt
        (10 ^ (h - 2) : ℝ) hLR (ht1_val d hd10) (by decide) (by positivity) hc_le (scale_odd_hm2 h hh)
        (fun P hP => by
          simp only [evenPrefix2Pals, Finset.mem_filter, Finset.mem_Ico] at hP
          have hlen := pal_digits_length_of_Ico (2 * h) P (by omega) hP.1.1 hP.1.2
          have hdvd := lemma1_1_even_pal_dvd_11 P hP.2.1 ⟨h, by omega⟩
          have ⟨ht0, _⟩ := pal_top2_digits (2 * h) P (by omega) hP.1.1 hP.1.2 hP.2.1
          have ht0' : (Nat.digits 10 P)[0]'(by omega) = (10 * s + d) / 10 :=
            ht0.trans (congrArg (· / 10) hP.2.2)
          have hPpos : 0 < P := lt_of_lt_of_le (by positivity) hP.1.1
          have hdig0 : (Nat.digits 10 P)[0]'(by omega) = P % 10 := by
            have := Nat.digits_def' (by decide : 1 < 10) hPpos; simp [this]
          have hmod_eq : P % 10 = (10 * s + d) / 10 := hdig0.symm.trans ht0'
          have hmod10 : P % 10 = s := by omega
          have hdm := Nat.div_add_mod P (10 ^ (2 * h - 2))
          have hml := Nat.mod_lt P (by positivity : 0 < 10 ^ (2 * h - 2))
          rw [hP.2.2, ← hG10] at hdm
          rw [← hG10] at hml
          have h1 : 10 * (10 * s + d) * G = 10 * G * (10 * s + d) := by ring
          have h2 : 10 * (10 * s + d + 1) * G = 10 * G * (10 * s + d) + 10 * G := by ring
          exact ⟨hmod10, hdvd, by omega, by omega⟩)
      have hc0 : (0 : ℝ) ≤ (c10 tgt s * c11Even tgt : ℝ) := by positivity
      have hcc : (c10 tgt s * c11Even tgt : ℝ) * ((evenPrefix2Pals h (10 * s + d)).card : ℝ) ≤
          (c10 tgt s * c11Even tgt : ℝ) * (10 ^ (h - 2) : ℝ) := mul_le_mul_of_nonneg_left hc_le hc0
      linarith
    calc ∑ d ∈ Finset.range 10,
            ((bandPairs (evenPrefix2Pals h (10 * s + d)) ((1000 + 900 * b.1) * G)
              ((1000 + 900 * (b.1 + 1)) * G) tgt).card : ℝ)
        ≤ ∑ d ∈ Finset.range 10,
            ((c10 tgt s * c11Even tgt : ℝ) *
              (((((oddT1Wits b s).getD d (0, 0)).1 - ((oddT1Wits b s).getD d (0, 0)).2 : ℕ) : ℝ) *
                (X : ℝ) / (110 * (10 ^ 8 : ℝ))) +
             (c10 tgt s * c11Even tgt : ℝ) * (10 ^ (h - 2) : ℝ)) := Finset.sum_le_sum hstep
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, ← Nat.cast_sum]
          simp only [Nat.cast_ofNat]
          ring
  -- 3. `oddRemPals (h - 1) s`
  have hro_card : ((oddRemPals (h - 1) s).card : ℝ) ≤ (10 ^ (h - 1) : ℝ) / 9 := by
    have := card_oddRemPals_le (h - 1) s hs1 hs9
    have hr : (9 : ℝ) * ((oddRemPals (h - 1) s).card : ℝ) ≤ (10 ^ (h - 1) : ℝ) := by exact_mod_cast this
    linarith
  have hro_le := bandPairs_odd_le (oddRemPals (h - 1) s) s 1000000000 81
    (1000 + 900 * b.1) (1000 + 900 * (b.1 + 1)) 0 10 (oddRoWit b).1 (oddRoWit b).2 G X tgt
    (11 * (h - 1)) sq_hi ((10 ^ (h - 1) : ℝ) / 9) hLR (odd_ro_valid b) (by decide)
    (by positivity) hro_card hR_le_sq (scale_odd_rem h hh)
    (fun r hr => oddRemPals_dev (h - 1) s r hs1 hs9 hr)
    (fun P hP => by
      rw [oddRemPals, Finset.mem_biUnion] at hP
      rcases hP with ⟨j, hj, hPj⟩
      simp only [oddLeadPals, Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton] at hPj
      have hlt : P < 10 * G := by
        rw [hG10]
        have hj' := Finset.mem_range.mp hj
        exact lt_of_lt_of_le hPj.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
      exact ⟨hPj.2.2, by rw [zero_mul]; exact Nat.zero_le P, le_of_lt hlt⟩)
  -- 4. `oddLeadPals (h - 1) {s}` (`t = 2`)
  have ht2_card : ((oddLeadPals (h - 1) {s}).card : ℝ) ≤ (10 ^ (h - 1) : ℝ) := by
    exact_mod_cast le_of_eq (oddLeadPals_singleton_card (h - 1) s hs1 hs9)
  have ht2_le := bandPairs_odd_le (oddLeadPals (h - 1) {s}) s 1000000000 1
    (1000 + 900 * b.1) (1000 + 900 * (b.1 + 1)) (10 * s) (10 * (s + 1))
    (oddT2Wit b s).1 (oddT2Wit b s).2 G X tgt 11 sq_hi (10 ^ (h - 1) : ℝ) hLR
    (odd_t2_valid b s hs1 hs9) (by decide) (by positivity) ht2_card hR_le_sq (scale_odd_hm1 h hh)
    (fun r hr => oddLeadPals_singleton_dev (h - 1) s r hs1 hs9 hr)
    (fun P hP => by
      simp only [oddLeadPals, Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton] at hP
      have ⟨hloP, hhiP⟩ := pal_leading_digit_bounds (h - 1) P hP.1.1 hP.1.2 hP.2.1
      rw [hP.2.2] at hloP hhiP
      have hpow : 10 ^ (2 * (h - 1)) = 10 * G := by
        rw [hG10]; exact congrArg (10 ^ ·) (by omega)
      rw [hpow] at hloP hhiP
      have h1 : 10 * s * G = s * (10 * G) := by ring
      have h2 : 10 * (s + 1) * G = (s + 1) * (10 * G) := by ring
      exact ⟨hP.2.2, by omega, by omega⟩)
  -- 5. `fixedPrefixPals h 2 (pref2 (10 * s + d))` for `d < 10` (`t = 0`)
  have ht0_le : ∑ d ∈ Finset.range 10,
        ((bandPairs (fixedPrefixPals h 2 (pref2 (10 * s + d)))
          ((1000 + 900 * b.1) * G) ((1000 + 900 * (b.1 + 1)) * G) tgt).card : ℝ) ≤
      (c10 tgt s : ℝ) *
        (((∑ d ∈ Finset.range 10, (((oddT0Wits b s).getD d (0, 0)).1 - ((oddT0Wits b s).getD d (0, 0)).2) : ℕ) : ℝ) *
          (X : ℝ) / (110 * (10 ^ 8 : ℝ))) +
      (c10 tgt s : ℝ) * (10 * (10 ^ (h - 1) : ℝ)) +
      (c10 tgt s : ℝ) * (100 * ((sq_hi : ℝ) / 110 + 1)) := by
    have hstep : ∀ d ∈ Finset.range 10,
        ((bandPairs (fixedPrefixPals h 2 (pref2 (10 * s + d)))
          ((1000 + 900 * b.1) * G) ((1000 + 900 * (b.1 + 1)) * G) tgt).card : ℝ) ≤
          (c10 tgt s : ℝ) *
            (((((oddT0Wits b s).getD d (0, 0)).1 - ((oddT0Wits b s).getD d (0, 0)).2 : ℕ) : ℝ) *
              (X : ℝ) / (110 * (10 ^ 8 : ℝ))) +
          (c10 tgt s : ℝ) * (10 ^ (h - 1) : ℝ) +
          (c10 tgt s : ℝ) * (10 * ((sq_hi : ℝ) / 110 + 1)) := by
      intro d hd
      have hd10 := Finset.mem_range.mp hd
      have hfix := lemma2_1_fixed_prefix h 2 (pref2 (10 * s + d)) (by decide) (by omega)
        (fun _ => by simp only [pref2, ↓reduceIte]; omega)
        (fun i => by rcases i with ⟨idx, _⟩; simp only [pref2]; split_ifs <;> omega)
      have hc_eq : (fixedPrefixPals h 2 (pref2 (10 * s + d))).card = 10 ^ (h - 1) :=
        hfix.1.trans (congrArg (10 ^ ·) (by omega))
      have hc_le : ((fixedPrefixPals h 2 (pref2 (10 * s + d))).card : ℝ) ≤ (10 ^ (h - 1) : ℝ) := by
        exact_mod_cast le_of_eq hc_eq
      have hdev : ∀ r < 11, 11 * ((fixedPrefixPals h 2 (pref2 (10 * s + d))).filter (fun P => P % 11 = r)).card ≤
          (fixedPrefixPals h 2 (pref2 (10 * s + d))).card + 10 := by
        intro r hr
        have := hfix.2 r hr; rw [abs_le] at this; omega
      have hb := bandPairs_odd_le (fixedPrefixPals h 2 (pref2 (10 * s + d))) s 1000000000 1
        (1000 + 900 * b.1) (1000 + 900 * (b.1 + 1)) (100 * (10 * s + d)) (100 * (10 * s + d + 1))
        ((oddT0Wits b s).getD d (0, 0)).1 ((oddT0Wits b s).getD d (0, 0)).2 G X tgt
        10 sq_hi (10 ^ (h - 1) : ℝ) hLR (ht0_val d hd10) (by decide) (by positivity) hc_le
        hR_le_sq (scale_odd_hm1 h hh) hdev
        (fun P hP => by
          have ⟨hm10, hloP, hhiP⟩ := fixedPrefix2_mem_props h (10 * s + d) P (by omega) (by omega) (by omega) hP
          rw [← hG100] at hloP hhiP
          have h1 : 100 * (10 * s + d) * G = (10 * s + d) * (100 * G) := by ring
          have h2 : 100 * (10 * s + d + 1) * G = (10 * s + d + 1) * (100 * G) := by ring
          exact ⟨by omega, by omega, by omega⟩)
      have hc0 : (0 : ℝ) ≤ (c10 tgt s : ℝ) := by positivity
      have hmul10 : (c10 tgt s : ℝ) * ((10 : ℕ) : ℝ) * ((sq_hi : ℝ) / 110 + 1) =
          (c10 tgt s : ℝ) * (10 * ((sq_hi : ℝ) / 110 + 1)) := by push_cast; ring
      rw [hmul10] at hb
      have hcc : (c10 tgt s : ℝ) * ((fixedPrefixPals h 2 (pref2 (10 * s + d))).card : ℝ) ≤
          (c10 tgt s : ℝ) * (10 ^ (h - 1) : ℝ) := mul_le_mul_of_nonneg_left hc_le hc0
      linarith
    calc ∑ d ∈ Finset.range 10,
            ((bandPairs (fixedPrefixPals h 2 (pref2 (10 * s + d)))
              ((1000 + 900 * b.1) * G) ((1000 + 900 * (b.1 + 1)) * G) tgt).card : ℝ)
        ≤ ∑ d ∈ Finset.range 10,
            ((c10 tgt s : ℝ) *
              (((((oddT0Wits b s).getD d (0, 0)).1 - ((oddT0Wits b s).getD d (0, 0)).2 : ℕ) : ℝ) *
                (X : ℝ) / (110 * (10 ^ 8 : ℝ))) +
             (c10 tgt s : ℝ) * (10 ^ (h - 1) : ℝ) +
             (c10 tgt s : ℝ) * (10 * ((sq_hi : ℝ) / 110 + 1))) := Finset.sum_le_sum hstep
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div,
            ← Finset.sum_mul, ← Nat.cast_sum]
          simp only [Nat.cast_ofNat]
          ring
  have hev_sum_r : ((((oddReWit b).1 - (oddReWit b).2 : ℕ) : ℝ) +
      ((∑ d ∈ Finset.range 10, (((oddT1Wits b s).getD d (0, 0)).1 - ((oddT1Wits b s).getD d (0, 0)).2) : ℕ) : ℝ)) =
      ((oddEvSum b).get s : ℝ) := by exact_mod_cast ht1_sum
  have hod_sum_r : ((((oddRoWit b).1 - (oddRoWit b).2 : ℕ) : ℝ) +
      (((oddT2Wit b s).1 - (oddT2Wit b s).2 : ℕ) : ℝ) +
      ((∑ d ∈ Finset.range 10, (((oddT0Wits b s).getD d (0, 0)).1 - ((oddT0Wits b s).getD d (0, 0)).2) : ℕ) : ℝ)) =
      ((oddOdSum b).get s : ℝ) := by exact_mod_cast ht0_sum
  have hc0 : (0 : ℝ) ≤ (c10 tgt s : ℝ) := by positivity
  have hce0 : (0 : ℝ) ≤ (c10 tgt s * c11Even tgt : ℝ) := by positivity
  have h11h : ((11 * (h - 1) : ℕ) : ℝ) ≤ 11 * (h : ℝ) := by
    have : 11 * (h - 1) ≤ 11 * h := by omega
    exact_mod_cast this
  have hsq1 : (0 : ℝ) ≤ (sq_hi : ℝ) / 110 + 1 := by positivity
  have hmul11 : (c10 tgt s : ℝ) * ((11 : ℕ) : ℝ) * ((sq_hi : ℝ) / 110 + 1) =
      (c10 tgt s : ℝ) * (11 : ℝ) * ((sq_hi : ℝ) / 110 + 1) := by push_cast; rfl
  rw [hmul11] at ht2_le
  have hre_c : (c10 tgt s * c11Even tgt : ℝ) * ((evenRemPals (h - 1) s).card : ℝ) ≤
      (c10 tgt s * c11Even tgt : ℝ) * ((10 ^ (h - 1) : ℝ) / 9) :=
    mul_le_mul_of_nonneg_left hre_card hce0
  have hro_c : (c10 tgt s : ℝ) * ((oddRemPals (h - 1) s).card : ℝ) ≤
      (c10 tgt s : ℝ) * ((10 ^ (h - 1) : ℝ) / 9) :=
    mul_le_mul_of_nonneg_left hro_card hc0
  have ht2_c : (c10 tgt s : ℝ) * ((oddLeadPals (h - 1) {s}).card : ℝ) ≤
      (c10 tgt s : ℝ) * (10 ^ (h - 1) : ℝ) :=
    mul_le_mul_of_nonneg_left ht2_card hc0
  have hro_e : (c10 tgt s : ℝ) * ((11 * (h - 1) : ℕ) : ℝ) * ((sq_hi : ℝ) / 110 + 1) ≤
      (c10 tgt s : ℝ) * (11 * (h : ℝ)) * ((sq_hi : ℝ) / 110 + 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h11h hc0) hsq1
  have hcomb_ev :
      (c10 tgt s * c11Even tgt : ℝ) * ((10 ^ (h - 1) : ℝ) / 9) +
      (c10 tgt s * c11Even tgt : ℝ) * (10 * (10 ^ (h - 2) : ℝ)) =
      (c10 tgt s * c11Even tgt : ℝ) * ((10 ^ (h - 1) : ℝ) / 9 + 10 * (10 ^ (h - 2) : ℝ)) := by ring
  have hcomb_od :
      (c10 tgt s : ℝ) * ((10 ^ (h - 1) : ℝ) / 9) +
      (c10 tgt s : ℝ) * (10 ^ (h - 1) : ℝ) +
      (c10 tgt s : ℝ) * (10 * (10 ^ (h - 1) : ℝ)) =
      (c10 tgt s : ℝ) * ((10 ^ (h - 1) : ℝ) * 10 / 9 + 10 * (10 ^ (h - 1) : ℝ)) := by ring
  have hcomb_err :
      (c10 tgt s : ℝ) * (11 * (h : ℝ)) * ((sq_hi : ℝ) / 110 + 1) +
      (c10 tgt s : ℝ) * (11 : ℝ) * ((sq_hi : ℝ) / 110 + 1) +
      (c10 tgt s : ℝ) * (100 * ((sq_hi : ℝ) / 110 + 1)) =
      (c10 tgt s : ℝ) * ((111 + 11 * (h : ℝ)) * ((sq_hi : ℝ) / 110 + 1)) := by ring
  have hsum_even_main :
      (c10 tgt s * c11Even tgt : ℝ) * ((((oddReWit b).1 - (oddReWit b).2 : ℕ) : ℝ) * (X : ℝ) / (110 * (10 ^ 8 : ℝ))) +
      (c10 tgt s * c11Even tgt : ℝ) * (((∑ d ∈ Finset.range 10, (((oddT1Wits b s).getD d (0, 0)).1 - ((oddT1Wits b s).getD d (0, 0)).2) : ℕ) : ℝ) * (X : ℝ) / (110 * (10 ^ 8 : ℝ))) =
      (c10 tgt s * c11Even tgt : ℝ) * (((oddEvSum b).get s : ℝ) * (X : ℝ) / (110 * (10 ^ 8 : ℝ))) := by
    rw [← hev_sum_r]; ring
  have hsum_odd_main :
      (c10 tgt s : ℝ) * ((((oddRoWit b).1 - (oddRoWit b).2 : ℕ) : ℝ) * (X : ℝ) / (110 * (10 ^ 8 : ℝ))) +
      (c10 tgt s : ℝ) * ((((oddT2Wit b s).1 - (oddT2Wit b s).2 : ℕ) : ℝ) * (X : ℝ) / (110 * (10 ^ 8 : ℝ))) +
      (c10 tgt s : ℝ) * (((∑ d ∈ Finset.range 10, (((oddT0Wits b s).getD d (0, 0)).1 - ((oddT0Wits b s).getD d (0, 0)).2) : ℕ) : ℝ) * (X : ℝ) / (110 * (10 ^ 8 : ℝ))) =
      (c10 tgt s : ℝ) * (((oddOdSum b).get s : ℝ) * (X : ℝ) / (110 * (10 ^ 8 : ℝ))) := by
    rw [← hod_sum_r]; ring
  linarith

lemma shell_partition_odd_cell (h : ℕ) (hh : 3 ≤ h) (b : Fin 10) (tgt : ℕ) (htgt : tgt < 110) :
    (((9000000 - cellOcc (oddEvSum b) (oddOdSum b) tgt : ℕ) : ℝ) * ((10 ^ (2 * h + 1) : ℕ) : ℝ)) /
        (110 * (10 ^ 8 : ℝ)) ≤
      ((shellCellMiss (10 ^ (2 * h - 3)) b tgt).card : ℝ) + 1 +
      (∑ s ∈ Finset.Icc 1 9,
        ((c10 tgt s * c11Even tgt : ℝ) * ((10 ^ (h - 1) : ℝ) / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
         (c10 tgt s : ℝ) * ((10 ^ (h - 1) : ℝ) * 10 / 9 + 10 * (10 ^ (h - 1) : ℝ)) +
         (c10 tgt s : ℝ) * ((111 + 11 * (h : ℝ)) * (((4 * 10 ^ h : ℕ) : ℝ) / 110 + 1)))) := by
  let X := 10 ^ (2 * h + 1)
  let G := 10 ^ (2 * h - 3)
  let sq_hi := 4 * 10 ^ h
  let L := (1000 + 900 * b.1) * G
  let R := (1000 + 900 * (b.1 + 1)) * G
  have hLR : 1000 + 900 * b.1 ≤ 1000 + 900 * (b.1 + 1) := by omega
  have hX_eq : X = 10000 * G := by
    dsimp only [X, G]
    have hpow : 10 ^ (2 * h + 1) = 10 ^ 4 * 10 ^ (2 * h - 3) := by
      rw [← pow_add]; exact congrArg (10 ^ ·) (by omega)
    have h104 : (10 ^ 4 : ℕ) = 10000 := by decide
    rw [hpow, h104]
  by_cases hocc_ge : 9000000 ≤ cellOcc (oddEvSum b) (oddOdSum b) tgt
  · have h0 : 9000000 - cellOcc (oddEvSum b) (oddOdSum b) tgt = 0 := by omega
    rw [h0, Nat.cast_zero, zero_mul, zero_div]
    have hsum0 : (0 : ℝ) ≤ ∑ s ∈ Finset.Icc 1 9,
        ((c10 tgt s * c11Even tgt : ℝ) * ((10 ^ (h - 1) : ℝ) / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
         (c10 tgt s : ℝ) * ((10 ^ (h - 1) : ℝ) * 10 / 9 + 10 * (10 ^ (h - 1) : ℝ)) +
         (c10 tgt s : ℝ) * ((111 + 11 * (h : ℝ)) * ((sq_hi : ℝ) / 110 + 1))) :=
      Finset.sum_nonneg fun s _ => by positivity
    linarith [Nat.cast_nonneg (α := ℝ) (shellCellMiss G b tgt).card]
  · have hT_split := shellCell_card_split G b tgt
    have hTpos_le := odd_Tpos_card_le h hh b tgt htgt
    have hbi := odd_allPairs_card_le h L R tgt
    have hall_le : ((odd_allPairs h L R tgt).card : ℝ) ≤
        (cellOcc (oddEvSum b) (oddOdSum b) tgt : ℝ) * (X : ℝ) / (110 * (10 ^ 8 : ℝ)) +
        ∑ s ∈ Finset.Icc 1 9,
          ((c10 tgt s * c11Even tgt : ℝ) * ((10 ^ (h - 1) : ℝ) / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
           (c10 tgt s : ℝ) * ((10 ^ (h - 1) : ℝ) * 10 / 9 + 10 * (10 ^ (h - 1) : ℝ)) +
           (c10 tgt s : ℝ) * ((111 + 11 * (h : ℝ)) * ((sq_hi : ℝ) / 110 + 1))) := by
      rw [cellOcc_eq_sum]
      have hrhs_eq : (((∑ s ∈ Finset.Icc 1 9, c10 tgt s * ((oddEvSum b).get s * c11Even tgt + (oddOdSum b).get s) : ℕ) : ℝ) * (X : ℝ)) / (110 * (10 ^ 8 : ℝ)) +
          ∑ s ∈ Finset.Icc 1 9,
            ((c10 tgt s * c11Even tgt : ℝ) * ((10 ^ (h - 1) : ℝ) / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
             (c10 tgt s : ℝ) * ((10 ^ (h - 1) : ℝ) * 10 / 9 + 10 * (10 ^ (h - 1) : ℝ)) +
             (c10 tgt s : ℝ) * ((111 + 11 * (h : ℝ)) * ((sq_hi : ℝ) / 110 + 1))) =
          ∑ s ∈ Finset.Icc 1 9,
            ((c10 tgt s * c11Even tgt : ℝ) * ((((oddEvSum b).get s : ℝ) * (X : ℝ)) / (110 * (10 ^ 8 : ℝ))) +
             (c10 tgt s : ℝ) * ((((oddOdSum b).get s : ℝ) * (X : ℝ)) / (110 * (10 ^ 8 : ℝ))) +
             (c10 tgt s * c11Even tgt : ℝ) * ((10 ^ (h - 1) : ℝ) / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
             (c10 tgt s : ℝ) * ((10 ^ (h - 1) : ℝ) * 10 / 9 + 10 * (10 ^ (h - 1) : ℝ)) +
             (c10 tgt s : ℝ) * ((111 + 11 * (h : ℝ)) * ((sq_hi : ℝ) / 110 + 1))) := by
        push_cast
        rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hrhs_eq]
      refine le_trans hbi (Finset.sum_le_sum fun s hs => ?_)
      have ⟨hs1, hs9⟩ := Finset.mem_Icc.mp hs
      exact odd_digit_s_bound h hh b tgt s hs1 hs9
    have hTge := sum_targets_band_ge L R tgt (Nat.mul_le_mul_right G hLR) htgt
    have hRL_eq : ((R - L : ℕ) : ℝ) / 110 = (9000000 : ℝ) * (X : ℝ) / (110 * (10 ^ 8 : ℝ)) := by
      have hadd : R = L + 900 * G := by dsimp only [L, R]; ring
      have hnat : R - L = 900 * G := by rw [hadd, Nat.add_sub_cancel_left]
      rw [hnat, hX_eq]; push_cast; ring
    have hsub_occ : ((9000000 - cellOcc (oddEvSum b) (oddOdSum b) tgt : ℕ) : ℝ) =
        (9000000 : ℝ) - (cellOcc (oddEvSum b) (oddOdSum b) tgt : ℝ) := by
      have hlt : cellOcc (oddEvSum b) (oddOdSum b) tgt ≤ 9000000 := by omega
      rw [Nat.cast_sub hlt, Nat.cast_ofNat]
    have hT_split_r : (((Finset.Ico L R).filter (fun n => n % 110 = tgt)).card : ℝ) =
        ((shellCellMiss G b tgt).card : ℝ) +
        ((@Finset.filter ℕ (fun n => ∃ k P : ℕ, IsPal P ∧ 1 ≤ P ∧ k ^ 2 + P = n)
          (Classical.decPred _) ((Finset.Ico L R).filter (fun n => n % 110 = tgt))).card : ℝ) := by
      exact_mod_cast hT_split
    have hTpos_r : ((@Finset.filter ℕ (fun n => ∃ k P : ℕ, IsPal P ∧ 1 ≤ P ∧ k ^ 2 + P = n)
          (Classical.decPred _) ((Finset.Ico L R).filter (fun n => n % 110 = tgt))).card : ℝ) ≤
        ((odd_allPairs h L R tgt).card : ℝ) := by exact_mod_cast hTpos_le
    rw [hsub_occ, sub_mul, sub_div]
    linarith

/-- Master 10-band × 110-residue partition bound for every odd digit length `D = 2h + 1` (`h ≥ 3`). -/
theorem shell_partition_odd (h : ℕ) (hh : 3 ≤ h) :
    (176880848 : ℝ) / (99 * (10 ^ 8 : ℝ)) -
      ((1100 + (4 * (10 ^ h : ℝ)) + 1 + 1100 * (11 * (10 ^ h : ℝ)) +
        10 * (999 + 99 * (h : ℝ)) * ((4 * (10 ^ h : ℝ)) + 110)) /
       (9 * (10 ^ (2 * h) : ℝ)))
      ≤ digitShare (2 * h + 1) := by
  classical
  let X := 10 ^ (2 * h + 1)
  let G := 10 ^ (2 * h - 3)
  let sq_hi := 4 * 10 ^ h
  let shellPosMiss := @Finset.filter ℕ NotPosRep (Classical.decPred _)
    (Finset.Ico (10 ^ (2 * h)) X)
  let shellEMiss := @Finset.filter ℕ InE (Classical.decPred _)
    (Finset.Ico (10 ^ (2 * h)) X)
  have hGpos : 0 < G := by dsimp only [G]; positivity
  have hX_eq : X = 10000 * G := by
    dsimp only [X, G]
    have hpow : 10 ^ (2 * h + 1) = 10 ^ 4 * 10 ^ (2 * h - 3) := by
      rw [← pow_add]; exact congrArg (10 ^ ·) (by omega)
    have h104 : (10 ^ 4 : ℕ) = 10000 := by decide
    rw [hpow, h104]
  have hG1000 : 1000 * G = 10 ^ (2 * h) := by
    dsimp only [G]
    have h103 : (10 ^ 3 : ℕ) = 1000 := by decide
    rw [← h103, ← pow_add]; exact congrArg (10 ^ ·) (by omega)
  have hsq_le : X ≤ sq_hi ^ 2 := by
    dsimp only [X, sq_hi]
    have : (4 * 10 ^ h) ^ 2 = 16 * 10 ^ (2 * h) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm h 2]; norm_num
    rw [this, pow_succ, mul_comm]
    exact Nat.mul_le_mul_right _ (by decide)
  have hcells_sum : ∑ b : Fin 10, ∑ tgt ∈ Finset.range 110, (shellCellMiss G b tgt).card = shellPosMiss.card :=
    shellCellMiss_sum_eq (2 * h + 1) G hGpos hG1000 hX_eq
  have hPosMiss_le : shellPosMiss.card ≤ shellEMiss.card + (sq_hi + 1) :=
    shellPosMiss_card_le (2 * h + 1) sq_hi hsq_le
  -- Sum `shell_partition_odd_cell` over all 10 bands `b` and 110 targets `tgt`!
  let F (tgt : ℕ) : ℝ :=
    ∑ s ∈ Finset.Icc 1 9,
      ((c10 tgt s * c11Even tgt : ℝ) * ((10 ^ (h - 1) : ℝ) / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
       (c10 tgt s : ℝ) * ((10 ^ (h - 1) : ℝ) * 10 / 9 + 10 * (10 ^ (h - 1) : ℝ)) +
       (c10 tgt s : ℝ) * ((111 + 11 * (h : ℝ)) * ((sq_hi : ℝ) / 110 + 1)))
  have hsum_all :
      (((∑ b : Fin 10, bandMiss (oddEvSum b) (oddOdSum b) : ℕ) : ℝ) * (X : ℝ)) / (110 * (10 ^ 8 : ℝ)) ≤
        (shellPosMiss.card : ℝ) + 1100 + 1100 * (11 * (10 ^ h : ℝ)) +
        10 * (999 + 99 * (h : ℝ)) * ((4 * (10 ^ h : ℝ)) + 110) := by
    have hL_eq :
        (((∑ b : Fin 10, bandMiss (oddEvSum b) (oddOdSum b) : ℕ) : ℝ) * (X : ℝ)) / (110 * (10 ^ 8 : ℝ)) =
        ∑ b : Fin 10, ∑ tgt ∈ Finset.range 110,
          (((9000000 - cellOcc (oddEvSum b) (oddOdSum b) tgt : ℕ) : ℝ) * (X : ℝ)) / (110 * (10 ^ 8 : ℝ)) := by
      simp_rw [bandMiss_eq_sum]
      push_cast
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul, Finset.sum_div]
    have hinner : ∀ b : Fin 10,
        ∑ tgt ∈ Finset.range 110, (((shellCellMiss G b tgt).card : ℝ) + 1 + F tgt) =
          (∑ tgt ∈ Finset.range 110, ((shellCellMiss G b tgt).card : ℝ)) +
          (∑ _tgt ∈ Finset.range 110, (1 : ℝ)) +
          (∑ tgt ∈ Finset.range 110, F tgt) := fun _ => by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hF_sum : ∑ tgt ∈ Finset.range 110, F tgt =
        ∑ _s ∈ Finset.Icc 1 9,
          ((110 : ℝ) * ((10 ^ (h - 1) : ℝ) / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
           (110 : ℝ) * ((10 ^ (h - 1) : ℝ) * 10 / 9 + 10 * (10 ^ (h - 1) : ℝ)) +
           (110 : ℝ) * ((111 + 11 * (h : ℝ)) * ((sq_hi : ℝ) / 110 + 1))) := by
      dsimp only [F]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs10 : s < 10 := by have := (Finset.mem_Icc.mp hs).2; omega
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        ← Finset.sum_mul]
      have hs1 : (∑ tgt ∈ Finset.range 110, (c10 tgt s * c11Even tgt : ℝ)) = 110 := by
        exact_mod_cast sum_c10_c11Even_mod110 s hs10
      have hs2 : (∑ tgt ∈ Finset.range 110, (c10 tgt s : ℝ)) = 110 := by
        exact_mod_cast sum_c10_mod110 s hs10
      rw [hs1, hs2]
    rw [hL_eq]
    calc ∑ b : Fin 10, ∑ tgt ∈ Finset.range 110,
            (((9000000 - cellOcc (oddEvSum b) (oddOdSum b) tgt : ℕ) : ℝ) * (X : ℝ)) / (110 * (10 ^ 8 : ℝ))
        ≤ ∑ b : Fin 10, ∑ tgt ∈ Finset.range 110,
            (((shellCellMiss G b tgt).card : ℝ) + 1 + F tgt) :=
          Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun tgt ht =>
            shell_partition_odd_cell h hh b tgt (Finset.mem_range.mp ht)
      _ = (shellPosMiss.card : ℝ) + 1100 +
          ∑ _b : Fin 10, ∑ _s ∈ Finset.Icc 1 9,
            ((110 : ℝ) * ((10 ^ (h - 1) : ℝ) / 9 + 10 * (10 ^ (h - 2) : ℝ)) +
             (110 : ℝ) * ((10 ^ (h - 1) : ℝ) * 10 / 9 + 10 * (10 ^ (h - 1) : ℝ)) +
             (110 : ℝ) * ((111 + 11 * (h : ℝ)) * ((sq_hi : ℝ) / 110 + 1))) := by
          simp_rw [hinner]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          have h1 : (∑ b : Fin 10, ∑ tgt ∈ Finset.range 110, ((shellCellMiss G b tgt).card : ℝ)) =
              (shellPosMiss.card : ℝ) := by exact_mod_cast hcells_sum
          have h2 : (∑ _b : Fin 10, ∑ _tgt ∈ Finset.range 110, (1 : ℝ)) = 1100 := by
            simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]; norm_num
          simp_rw [hF_sum]
          rw [h1, h2]
      _ = (shellPosMiss.card : ℝ) + 1100 + 1100 * (11 * (10 ^ h : ℝ)) +
          10 * (999 + 99 * (h : ℝ)) * ((4 * (10 ^ h : ℝ)) + 110) := by
          have h9 : (Finset.Icc 1 9).card = 9 := by decide
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Finset.sum_const, h9, nsmul_eq_mul]
          have hpow1 : (10 ^ (h - 1) : ℝ) = 10 * (10 ^ (h - 2) : ℝ) := by
            have : 10 ^ (h - 1) = 10 * 10 ^ (h - 2) := by
              rw [← pow_succ']; exact congrArg (10 ^ ·) (by omega)
            exact_mod_cast this
          have hpow0 : (10 ^ h : ℝ) = 100 * (10 ^ (h - 2) : ℝ) := by
            have : 10 ^ h = 10 ^ 2 * 10 ^ (h - 2) := by
              rw [← pow_add]; exact congrArg (10 ^ ·) (by omega)
            have hr : (10 ^ h : ℝ) = (10 ^ 2 : ℝ) * (10 ^ (h - 2) : ℝ) := by exact_mod_cast this
            linarith
          have hsq_r : (sq_hi : ℝ) = 4 * (10 ^ h : ℝ) := by dsimp only [sq_hi]; push_cast; rfl
          rw [hsq_r, hpow1, hpow0]
          simp only [Nat.cast_ofNat]
          ring
  rw [odd_total_miss] at hsum_all
  have hPos_r : (shellPosMiss.card : ℝ) ≤ (shellEMiss.card : ℝ) + 4 * (10 ^ h : ℝ) + 1 := by
    have hr : (shellPosMiss.card : ℝ) ≤ (shellEMiss.card : ℝ) + (4 * (10 ^ h : ℝ) + 1) := by
      exact_mod_cast hPosMiss_le
    linarith
  rw [digitShare]
  have hsub2 : 2 * h + 1 - 1 = 2 * h := by omega
  rw [hsub2]
  have hden_pos : (0 : ℝ) < (9 * (10 ^ (2 * h) : ℝ)) := by positivity
  have hden_eq : ((9 * 10 ^ (2 * h) : ℕ) : ℝ) = 9 * (10 ^ (2 * h) : ℝ) := by push_cast; rfl
  have hX_den : (X : ℝ) = 10 * (10 ^ (2 * h) : ℝ) := by
    have : X = 10 * 10 ^ (2 * h) := by dsimp only [X]; rw [pow_succ, mul_comm]
    exact_mod_cast this
  have hshell_eq : ((@Finset.filter ℕ InE (Classical.decPred _)
      (Finset.Ico (10 ^ (2 * h)) (10 ^ (2 * h + 1)))).card : ℝ) = (shellEMiss.card : ℝ) := rfl
  rw [hden_eq, hshell_eq, le_div_iff₀ hden_pos]
  have hmain_eq :
      ((176880848 : ℝ) / (99 * (10 ^ 8 : ℝ))) * (9 * (10 ^ (2 * h) : ℝ)) =
        ((176880848 : ℕ) : ℝ) * (X : ℝ) / (110 * (10 ^ 8 : ℝ)) := by
    rw [hX_den]; push_cast; ring
  have herr_mul :
      ((1100 + (4 * (10 ^ h : ℝ)) + 1 + 1100 * (11 * (10 ^ h : ℝ)) +
        10 * (999 + 99 * (h : ℝ)) * ((4 * (10 ^ h : ℝ)) + 110)) /
       (9 * (10 ^ (2 * h) : ℝ))) * (9 * (10 ^ (2 * h) : ℝ)) =
      1100 + (4 * (10 ^ h : ℝ)) + 1 + 1100 * (11 * (10 ^ h : ℝ)) +
        10 * (999 + 99 * (h : ℝ)) * ((4 * (10 ^ h : ℝ)) + 110) :=
    div_mul_cancel₀ _ (ne_of_gt hden_pos)
  rw [sub_mul, hmain_eq, herr_mul]
  linarith

/-! ### Part E: Theorem 2(b) finite floors, liminf shell floors, and lower density -/

lemma ratio_h_le_pow (h₀ h : ℕ) (hh : h₀ ≤ h) (h₀1 : 1 ≤ h₀) :
    (h : ℝ) * (10 ^ h₀ : ℝ) ≤ (h₀ : ℝ) * (10 ^ h : ℝ) := by
  induction h, hh using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hk1 : 1 ≤ k := le_trans h₀1 hk
    have h1 : ((k + 1 : ℕ) : ℝ) * (10 ^ h₀ : ℝ) ≤ 10 * ((k : ℝ) * (10 ^ h₀ : ℝ)) := by
      have : k + 1 ≤ 10 * k := by omega
      have hr : ((k + 1 : ℕ) : ℝ) ≤ 10 * (k : ℝ) := by exact_mod_cast this
      nlinarith [show (0 : ℝ) ≤ (10 ^ h₀ : ℝ) by positivity]
    have h2 : (10 ^ (k + 1) : ℝ) = 10 * (10 ^ k : ℝ) := by rw [pow_succ]; ring
    rw [h2]
    nlinarith

/-- **Theorem 2(b) (finite even floor at `D = 16` and all larger even `D`)**:
for every `h ≥ 8`, `s(2h) ≥ 11275/100000`. -/
theorem theorem2_b_finite_even_16 (h : ℕ) (hh : 8 ≤ h) :
    (11275 / 100000 : ℝ) ≤ digitShare (2 * h) := by
  have hpart := shell_partition_even h (by omega)
  have hden_pos : (0 : ℝ) < 9 * (10 ^ (2 * h - 1) : ℝ) := by positivity
  have hpow8 : (10 ^ 8 : ℝ) ≤ (10 ^ h : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 10) hh
  have hrat : (h : ℝ) * (10 ^ 8 : ℝ) ≤ 8 * (10 ^ h : ℝ) := by
    have := ratio_h_le_pow 8 h hh (by decide)
    rwa [Nat.cast_ofNat] at this
  have hpow_rel : (10 ^ (2 * h - 1) : ℝ) * 10 = (10 ^ h : ℝ) * (10 ^ h : ℝ) := by
    have : 10 ^ (2 * h - 1) * 10 = 10 ^ h * 10 ^ h := by
      rw [← pow_succ, ← pow_add]
      exact congrArg (10 ^ ·) (by omega)
    exact_mod_cast this
  have hnum_le : 1100 + (10 ^ h : ℝ) + 1 + 1100 * (2 * (10 ^ h : ℝ)) +
      10 * (900 + 99 * (h : ℝ)) * ((10 ^ h : ℝ) + 110) ≤
      (1132240060 / (99 * (10 ^ 8 : ℝ)) - 11275 / 100000) * (9 * (10 ^ (2 * h - 1) : ℝ)) := by
    have h10h_pos : (0 : ℝ) < (10 ^ h : ℝ) := by positivity
    have h1 : (10 ^ 16 : ℝ) ≤ (10 ^ h : ℝ) * (10 ^ h : ℝ) :=
      calc (10 ^ 16 : ℝ) = (10 ^ 8 : ℝ) * (10 ^ 8 : ℝ) := by norm_num
        _ ≤ (10 ^ h : ℝ) * (10 ^ h : ℝ) := mul_le_mul hpow8 hpow8 (by positivity) (by positivity)
    have hS : (10 ^ 8 : ℝ) * (10 ^ h : ℝ) ≤ (10 ^ h : ℝ) * (10 ^ h : ℝ) :=
      mul_le_mul_of_nonneg_right hpow8 (le_of_lt h10h_pos)
    have hhS : (10 ^ 8 : ℝ) * ((h : ℝ) * (10 ^ h : ℝ)) ≤ 8 * ((10 ^ h : ℝ) * (10 ^ h : ℝ)) :=
      calc (10 ^ 8 : ℝ) * ((h : ℝ) * (10 ^ h : ℝ))
          = ((h : ℝ) * (10 ^ 8 : ℝ)) * (10 ^ h : ℝ) := by ring
        _ ≤ (8 * (10 ^ h : ℝ)) * (10 ^ h : ℝ) := mul_le_mul_of_nonneg_right hrat (le_of_lt h10h_pos)
        _ = 8 * ((10 ^ h : ℝ) * (10 ^ h : ℝ)) := by ring
    have hh1 : (10 ^ 16 : ℝ) * (h : ℝ) ≤ 8 * ((10 ^ h : ℝ) * (10 ^ h : ℝ)) :=
      calc (10 ^ 16 : ℝ) * (h : ℝ)
          = (10 ^ 8 : ℝ) * ((h : ℝ) * (10 ^ 8 : ℝ)) := by ring
        _ ≤ (10 ^ 8 : ℝ) * (8 * (10 ^ h : ℝ)) := mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = 8 * ((10 ^ 8 : ℝ) * (10 ^ h : ℝ)) := by ring
        _ ≤ 8 * ((10 ^ h : ℝ) * (10 ^ h : ℝ)) := mul_le_mul_of_nonneg_left hS (by norm_num)
    have hexp : 1100 + (10 ^ h : ℝ) + 1 + 1100 * (2 * (10 ^ h : ℝ)) +
        10 * (900 + 99 * (h : ℝ)) * ((10 ^ h : ℝ) + 110) =
        990 * ((h : ℝ) * (10 ^ h : ℝ)) + 108900 * (h : ℝ) + 11201 * (10 ^ h : ℝ) + 991101 := by ring
    linarith
  have hdiv_le : (1100 + (10 ^ h : ℝ) + 1 + 1100 * (2 * (10 ^ h : ℝ)) +
      10 * (900 + 99 * (h : ℝ)) * ((10 ^ h : ℝ) + 110)) / (9 * (10 ^ (2 * h - 1) : ℝ)) ≤
      1132240060 / (99 * (10 ^ 8 : ℝ)) - 11275 / 100000 :=
    (div_le_iff₀ hden_pos).mpr hnum_le
  linarith

/-- **Theorem 2(b) (finite even floor at `D = 20` and all larger even `D`)**:
for every `h ≥ 10`, `s(2h) ≥ 11434/100000`. -/
theorem theorem2_b_finite_even_20 (h : ℕ) (hh : 10 ≤ h) :
    (11434 / 100000 : ℝ) ≤ digitShare (2 * h) := by
  have hpart := shell_partition_even h (by omega)
  have hden_pos : (0 : ℝ) < 9 * (10 ^ (2 * h - 1) : ℝ) := by positivity
  have hpow10 : (10 ^ 10 : ℝ) ≤ (10 ^ h : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 10) hh
  have hrat : (h : ℝ) * (10 ^ 10 : ℝ) ≤ 10 * (10 ^ h : ℝ) := by
    have := ratio_h_le_pow 10 h hh (by decide)
    rwa [Nat.cast_ofNat] at this
  have hpow_rel : (10 ^ (2 * h - 1) : ℝ) * 10 = (10 ^ h : ℝ) * (10 ^ h : ℝ) := by
    have : 10 ^ (2 * h - 1) * 10 = 10 ^ h * 10 ^ h := by
      rw [← pow_succ, ← pow_add]
      exact congrArg (10 ^ ·) (by omega)
    exact_mod_cast this
  have hnum_le : 1100 + (10 ^ h : ℝ) + 1 + 1100 * (2 * (10 ^ h : ℝ)) +
      10 * (900 + 99 * (h : ℝ)) * ((10 ^ h : ℝ) + 110) ≤
      (1132240060 / (99 * (10 ^ 8 : ℝ)) - 11434 / 100000) * (9 * (10 ^ (2 * h - 1) : ℝ)) := by
    have h10h_pos : (0 : ℝ) < (10 ^ h : ℝ) := by positivity
    have h1 : (10 ^ 20 : ℝ) ≤ (10 ^ h : ℝ) * (10 ^ h : ℝ) :=
      calc (10 ^ 20 : ℝ) = (10 ^ 10 : ℝ) * (10 ^ 10 : ℝ) := by norm_num
        _ ≤ (10 ^ h : ℝ) * (10 ^ h : ℝ) := mul_le_mul hpow10 hpow10 (by positivity) (by positivity)
    have hS : (10 ^ 10 : ℝ) * (10 ^ h : ℝ) ≤ (10 ^ h : ℝ) * (10 ^ h : ℝ) :=
      mul_le_mul_of_nonneg_right hpow10 (le_of_lt h10h_pos)
    have hhS : (10 ^ 10 : ℝ) * ((h : ℝ) * (10 ^ h : ℝ)) ≤ 10 * ((10 ^ h : ℝ) * (10 ^ h : ℝ)) :=
      calc (10 ^ 10 : ℝ) * ((h : ℝ) * (10 ^ h : ℝ))
          = ((h : ℝ) * (10 ^ 10 : ℝ)) * (10 ^ h : ℝ) := by ring
        _ ≤ (10 * (10 ^ h : ℝ)) * (10 ^ h : ℝ) := mul_le_mul_of_nonneg_right hrat (le_of_lt h10h_pos)
        _ = 10 * ((10 ^ h : ℝ) * (10 ^ h : ℝ)) := by ring
    have hh1 : (10 ^ 20 : ℝ) * (h : ℝ) ≤ 10 * ((10 ^ h : ℝ) * (10 ^ h : ℝ)) :=
      calc (10 ^ 20 : ℝ) * (h : ℝ)
          = (10 ^ 10 : ℝ) * ((h : ℝ) * (10 ^ 10 : ℝ)) := by ring
        _ ≤ (10 ^ 10 : ℝ) * (10 * (10 ^ h : ℝ)) := mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = 10 * ((10 ^ 10 : ℝ) * (10 ^ h : ℝ)) := by ring
        _ ≤ 10 * ((10 ^ h : ℝ) * (10 ^ h : ℝ)) := mul_le_mul_of_nonneg_left hS (by norm_num)
    have hexp : 1100 + (10 ^ h : ℝ) + 1 + 1100 * (2 * (10 ^ h : ℝ)) +
        10 * (900 + 99 * (h : ℝ)) * ((10 ^ h : ℝ) + 110) =
        990 * ((h : ℝ) * (10 ^ h : ℝ)) + 108900 * (h : ℝ) + 11201 * (10 ^ h : ℝ) + 991101 := by ring
    linarith
  have hdiv_le : (1100 + (10 ^ h : ℝ) + 1 + 1100 * (2 * (10 ^ h : ℝ)) +
      10 * (900 + 99 * (h : ℝ)) * ((10 ^ h : ℝ) + 110)) / (9 * (10 ^ (2 * h - 1) : ℝ)) ≤
      1132240060 / (99 * (10 ^ 8 : ℝ)) - 11434 / 100000 :=
    (div_le_iff₀ hden_pos).mpr hnum_le
  linarith

/-- **Theorem 2(b) (finite odd floor at `D = 19` and all larger odd `D`)**:
for every `h ≥ 9`, `s(2h + 1) ≥ 1781/100000`. -/
theorem theorem2_b_finite_odd_19 (h : ℕ) (hh : 9 ≤ h) :
    (1781 / 100000 : ℝ) ≤ digitShare (2 * h + 1) := by
  have hpart := shell_partition_odd h (by omega)
  have hden_pos : (0 : ℝ) < 9 * (10 ^ (2 * h) : ℝ) := by positivity
  have hpow9 : (10 ^ 9 : ℝ) ≤ (10 ^ h : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 10) hh
  have hrat : (h : ℝ) * (10 ^ 9 : ℝ) ≤ 9 * (10 ^ h : ℝ) := by
    have := ratio_h_le_pow 9 h hh (by decide)
    rwa [Nat.cast_ofNat] at this
  have hpow_rel : (10 ^ (2 * h) : ℝ) = (10 ^ h : ℝ) * (10 ^ h : ℝ) := by
    have : 10 ^ (2 * h) = 10 ^ h * 10 ^ h := by
      rw [← pow_add]
      exact congrArg (10 ^ ·) (by omega)
    exact_mod_cast this
  have hnum_le : 1100 + (4 * (10 ^ h : ℝ)) + 1 + 1100 * (11 * (10 ^ h : ℝ)) +
      10 * (999 + 99 * (h : ℝ)) * ((4 * (10 ^ h : ℝ)) + 110) ≤
      (176880848 / (99 * (10 ^ 8 : ℝ)) - 1781 / 100000) * (9 * (10 ^ (2 * h) : ℝ)) := by
    have h10h_pos : (0 : ℝ) < (10 ^ h : ℝ) := by positivity
    have h1 : (10 ^ 18 : ℝ) ≤ (10 ^ h : ℝ) * (10 ^ h : ℝ) :=
      calc (10 ^ 18 : ℝ) = (10 ^ 9 : ℝ) * (10 ^ 9 : ℝ) := by norm_num
        _ ≤ (10 ^ h : ℝ) * (10 ^ h : ℝ) := mul_le_mul hpow9 hpow9 (by positivity) (by positivity)
    have hS : (10 ^ 9 : ℝ) * (10 ^ h : ℝ) ≤ (10 ^ h : ℝ) * (10 ^ h : ℝ) :=
      mul_le_mul_of_nonneg_right hpow9 (le_of_lt h10h_pos)
    have hhS : (10 ^ 9 : ℝ) * ((h : ℝ) * (10 ^ h : ℝ)) ≤ 9 * ((10 ^ h : ℝ) * (10 ^ h : ℝ)) :=
      calc (10 ^ 9 : ℝ) * ((h : ℝ) * (10 ^ h : ℝ))
          = ((h : ℝ) * (10 ^ 9 : ℝ)) * (10 ^ h : ℝ) := by ring
        _ ≤ (9 * (10 ^ h : ℝ)) * (10 ^ h : ℝ) := mul_le_mul_of_nonneg_right hrat (le_of_lt h10h_pos)
        _ = 9 * ((10 ^ h : ℝ) * (10 ^ h : ℝ)) := by ring
    have hh1 : (10 ^ 18 : ℝ) * (h : ℝ) ≤ 9 * ((10 ^ h : ℝ) * (10 ^ h : ℝ)) :=
      calc (10 ^ 18 : ℝ) * (h : ℝ)
          = (10 ^ 9 : ℝ) * ((h : ℝ) * (10 ^ 9 : ℝ)) := by ring
        _ ≤ (10 ^ 9 : ℝ) * (9 * (10 ^ h : ℝ)) := mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = 9 * ((10 ^ 9 : ℝ) * (10 ^ h : ℝ)) := by ring
        _ ≤ 9 * ((10 ^ h : ℝ) * (10 ^ h : ℝ)) := mul_le_mul_of_nonneg_left hS (by norm_num)
    have hexp : 1100 + (4 * (10 ^ h : ℝ)) + 1 + 1100 * (11 * (10 ^ h : ℝ)) +
        10 * (999 + 99 * (h : ℝ)) * ((4 * (10 ^ h : ℝ)) + 110) =
        3960 * ((h : ℝ) * (10 ^ h : ℝ)) + 108900 * (h : ℝ) + 52064 * (10 ^ h : ℝ) + 1100001 := by ring
    linarith
  have hdiv_le : (1100 + (4 * (10 ^ h : ℝ)) + 1 + 1100 * (11 * (10 ^ h : ℝ)) +
      10 * (999 + 99 * (h : ℝ)) * ((4 * (10 ^ h : ℝ)) + 110)) / (9 * (10 ^ (2 * h) : ℝ)) ≤
      176880848 / (99 * (10 ^ 8 : ℝ)) - 1781 / 100000 :=
    (div_le_iff₀ hden_pos).mpr hnum_le
  linarith

/-- **Theorem 2(b) (even-shell `liminf`)**:
`liminf_{h → ∞} s(2h) ≥ 11435/100000`. -/
theorem theorem2_b_even_liminf :
    (11435 / 100000 : ℝ) ≤ Filter.liminf (fun h : ℕ => digitShare (2 * h)) Filter.atTop := by
  classical
  apply le_liminf_atTop_of_eventually_ge
  · intro h; exact digitShare_le_one (2 * h)
  · intro b hb
    have hlim : (11435 / 100000 : ℝ) < (1132240060 : ℝ) / (99 * (10 ^ 8 : ℝ)) := by norm_num
    have hgap : 0 < (1132240060 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b := by linarith
    obtain ⟨M, hM⟩ := exists_nat_gt ((2000000 : ℝ) / ((1132240060 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b))
    rw [Filter.eventually_atTop]
    refine ⟨max 3 M, fun h hh => ?_⟩
    have hh3 : 3 ≤ h := le_trans (le_max_left _ _) hh
    have hMh : M ≤ h := le_trans (le_max_right _ _) hh
    have hpart := shell_partition_even h hh3
    have hden_pos : (0 : ℝ) < 9 * (10 ^ (2 * h - 1) : ℝ) := by positivity
    have h1_le_h : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
    have h1_le_S : (1 : ℝ) ≤ (10 ^ h : ℝ) := by exact_mod_cast Nat.one_le_pow h 10 (by decide)
    have hsq_le_S : (h : ℝ) * (h : ℝ) ≤ (10 ^ h : ℝ) := by
      have := sq_le_ten_pow h; rw [sq] at this; exact_mod_cast this
    have hpow_rel : (10 ^ (2 * h - 1) : ℝ) * 10 = (10 ^ h : ℝ) * (10 ^ h : ℝ) := by
      have : 10 ^ (2 * h - 1) * 10 = 10 ^ h * 10 ^ h := by
        rw [← pow_succ, ← pow_add]
        exact congrArg (10 ^ ·) (by omega)
      exact_mod_cast this
    have hM_lt_h : (2000000 : ℝ) / ((1132240060 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b) < (h : ℝ) :=
      lt_of_lt_of_le hM (by exact_mod_cast hMh)
    have herr : (2000000 : ℝ) < (h : ℝ) * ((1132240060 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b) :=
      (div_lt_iff₀ hgap).mp hM_lt_h
    have hnum_le : 1100 + (10 ^ h : ℝ) + 1 + 1100 * (2 * (10 ^ h : ℝ)) +
        10 * (900 + 99 * (h : ℝ)) * ((10 ^ h : ℝ) + 110) ≤
        ((1132240060 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b) * (9 * (10 ^ (2 * h - 1) : ℝ)) := by
      have hbrack : 1100 + (10 ^ h : ℝ) + 1 + 1100 * (2 * (10 ^ h : ℝ)) +
          10 * (900 + 99 * (h : ℝ)) * ((10 ^ h : ℝ) + 110) ≤
          1800000 * ((h : ℝ) * (10 ^ h : ℝ)) := by
        have h1 : (1 : ℝ) ≤ (h : ℝ) * (10 ^ h : ℝ) := by nlinarith
        have h2 : (h : ℝ) ≤ (h : ℝ) * (10 ^ h : ℝ) := by nlinarith
        have h3 : (10 ^ h : ℝ) ≤ (h : ℝ) * (10 ^ h : ℝ) := by nlinarith
        have hexp : 1100 + (10 ^ h : ℝ) + 1 + 1100 * (2 * (10 ^ h : ℝ)) +
            10 * (900 + 99 * (h : ℝ)) * ((10 ^ h : ℝ) + 110) =
            990 * ((h : ℝ) * (10 ^ h : ℝ)) + 108900 * (h : ℝ) + 11201 * (10 ^ h : ℝ) + 991101 := by ring
        linarith
      have hhhS : ((h : ℝ) * (h : ℝ)) * (10 ^ h : ℝ) ≤ (10 ^ h : ℝ) * (10 ^ h : ℝ) :=
        mul_le_mul_of_nonneg_right hsq_le_S (by positivity)
      have hstep1 : 1800000 * ((h : ℝ) * (10 ^ h : ℝ)) ≤
          (9 / 10 : ℝ) * ((h : ℝ) * ((1132240060 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b)) * ((h : ℝ) * (10 ^ h : ℝ)) := by
        have h18 : (1800000 : ℝ) ≤ (9 / 10 : ℝ) * ((h : ℝ) * ((1132240060 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b)) := by
          linarith
        exact mul_le_mul_of_nonneg_right h18 (by positivity)
      have hstep2 : (9 / 10 : ℝ) * ((h : ℝ) * ((1132240060 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b)) * ((h : ℝ) * (10 ^ h : ℝ)) =
          ((9 / 10 : ℝ) * ((1132240060 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b)) * (((h : ℝ) * (h : ℝ)) * (10 ^ h : ℝ)) := by ring
      have hstep3 : ((9 / 10 : ℝ) * ((1132240060 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b)) * (((h : ℝ) * (h : ℝ)) * (10 ^ h : ℝ)) ≤
          ((9 / 10 : ℝ) * ((1132240060 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b)) * ((10 ^ h : ℝ) * (10 ^ h : ℝ)) :=
        mul_le_mul_of_nonneg_left hhhS (by positivity)
      have hstep4 : ((9 / 10 : ℝ) * ((1132240060 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b)) * ((10 ^ h : ℝ) * (10 ^ h : ℝ)) =
          ((1132240060 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b) * (9 * (10 ^ (2 * h - 1) : ℝ)) := by
        rw [← hpow_rel]; ring
      linarith
    have hdiv_le : (1100 + (10 ^ h : ℝ) + 1 + 1100 * (2 * (10 ^ h : ℝ)) +
        10 * (900 + 99 * (h : ℝ)) * ((10 ^ h : ℝ) + 110)) / (9 * (10 ^ (2 * h - 1) : ℝ)) ≤
        (1132240060 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b :=
      (div_le_iff₀ hden_pos).mpr hnum_le
    linarith

/-- **Theorem 2(b) (odd-shell `liminf`)**:
`liminf_{h → ∞} s(2h + 1) ≥ 1786/100000`. -/
theorem theorem2_b_odd_liminf :
    (1786 / 100000 : ℝ) ≤ Filter.liminf (fun h : ℕ => digitShare (2 * h + 1)) Filter.atTop := by
  classical
  apply le_liminf_atTop_of_eventually_ge
  · intro h; exact digitShare_le_one (2 * h + 1)
  · intro b hb
    have hlim : (1786 / 100000 : ℝ) < (176880848 : ℝ) / (99 * (10 ^ 8 : ℝ)) := by norm_num
    have hgap : 0 < (176880848 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b := by linarith
    obtain ⟨M, hM⟩ := exists_nat_gt ((200000 : ℝ) / ((176880848 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b))
    rw [Filter.eventually_atTop]
    refine ⟨max 3 M, fun h hh => ?_⟩
    have hh3 : 3 ≤ h := le_trans (le_max_left _ _) hh
    have hMh : M ≤ h := le_trans (le_max_right _ _) hh
    have hpart := shell_partition_odd h hh3
    have hden_pos : (0 : ℝ) < 9 * (10 ^ (2 * h) : ℝ) := by positivity
    have h1_le_h : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
    have h1_le_S : (1 : ℝ) ≤ (10 ^ h : ℝ) := by exact_mod_cast Nat.one_le_pow h 10 (by decide)
    have hsq_le_S : (h : ℝ) * (h : ℝ) ≤ (10 ^ h : ℝ) := by
      have := sq_le_ten_pow h; rw [sq] at this; exact_mod_cast this
    have hpow_rel : (10 ^ (2 * h) : ℝ) = (10 ^ h : ℝ) * (10 ^ h : ℝ) := by
      have : 10 ^ (2 * h) = 10 ^ h * 10 ^ h := by
        rw [← pow_add]
        exact congrArg (10 ^ ·) (by omega)
      exact_mod_cast this
    have hM_lt_h : (200000 : ℝ) / ((176880848 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b) < (h : ℝ) :=
      lt_of_lt_of_le hM (by exact_mod_cast hMh)
    have herr : (200000 : ℝ) < (h : ℝ) * ((176880848 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b) :=
      (div_lt_iff₀ hgap).mp hM_lt_h
    have hnum_le : 1100 + (4 * (10 ^ h : ℝ)) + 1 + 1100 * (11 * (10 ^ h : ℝ)) +
        10 * (999 + 99 * (h : ℝ)) * ((4 * (10 ^ h : ℝ)) + 110) ≤
        ((176880848 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b) * (9 * (10 ^ (2 * h) : ℝ)) := by
      have hbrack : 1100 + (4 * (10 ^ h : ℝ)) + 1 + 1100 * (11 * (10 ^ h : ℝ)) +
          10 * (999 + 99 * (h : ℝ)) * ((4 * (10 ^ h : ℝ)) + 110) ≤
          1800000 * ((h : ℝ) * (10 ^ h : ℝ)) := by
        have h1 : (1 : ℝ) ≤ (h : ℝ) * (10 ^ h : ℝ) := by nlinarith
        have h2 : (h : ℝ) ≤ (h : ℝ) * (10 ^ h : ℝ) := by nlinarith
        have h3 : (10 ^ h : ℝ) ≤ (h : ℝ) * (10 ^ h : ℝ) := by nlinarith
        have hexp : 1100 + (4 * (10 ^ h : ℝ)) + 1 + 1100 * (11 * (10 ^ h : ℝ)) +
            10 * (999 + 99 * (h : ℝ)) * ((4 * (10 ^ h : ℝ)) + 110) =
            3960 * ((h : ℝ) * (10 ^ h : ℝ)) + 108900 * (h : ℝ) + 52064 * (10 ^ h : ℝ) + 1100001 := by ring
        linarith
      have hhhS : ((h : ℝ) * (h : ℝ)) * (10 ^ h : ℝ) ≤ (10 ^ h : ℝ) * (10 ^ h : ℝ) :=
        mul_le_mul_of_nonneg_right hsq_le_S (by positivity)
      have hstep1 : 1800000 * ((h : ℝ) * (10 ^ h : ℝ)) ≤
          9 * ((h : ℝ) * ((176880848 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b)) * ((h : ℝ) * (10 ^ h : ℝ)) := by
        have h18 : (1800000 : ℝ) ≤ 9 * ((h : ℝ) * ((176880848 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b)) := by
          linarith
        exact mul_le_mul_of_nonneg_right h18 (by positivity)
      have hstep2 : 9 * ((h : ℝ) * ((176880848 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b)) * ((h : ℝ) * (10 ^ h : ℝ)) =
          (9 * ((176880848 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b)) * (((h : ℝ) * (h : ℝ)) * (10 ^ h : ℝ)) := by ring
      have hstep3 : (9 * ((176880848 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b)) * (((h : ℝ) * (h : ℝ)) * (10 ^ h : ℝ)) ≤
          (9 * ((176880848 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b)) * ((10 ^ h : ℝ) * (10 ^ h : ℝ)) :=
        mul_le_mul_of_nonneg_left hhhS (by positivity)
      have hstep4 : (9 * ((176880848 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b)) * ((10 ^ h : ℝ) * (10 ^ h : ℝ)) =
          ((176880848 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b) * (9 * (10 ^ (2 * h) : ℝ)) := by
        rw [← hpow_rel]; ring
      linarith
    have hdiv_le : (1100 + (4 * (10 ^ h : ℝ)) + 1 + 1100 * (11 * (10 ^ h : ℝ)) +
        10 * (999 + 99 * (h : ℝ)) * ((4 * (10 ^ h : ℝ)) + 110)) / (9 * (10 ^ (2 * h) : ℝ)) ≤
        (176880848 : ℝ) / (99 * (10 ^ 8 : ℝ)) - b :=
      (div_le_iff₀ hden_pos).mpr hnum_le
    linarith

/-! ### Shell-floors-to-lower-density envelope and `837/281941` lower density -/

lemma digitShare_nonneg (D : ℕ) : 0 ≤ digitShare D := by
  rw [digitShare]; positivity

lemma Ecount_split_shell (D : ℕ) (hD : 1 ≤ D) :
    Ecount (10 ^ D - 1) =
      Ecount (10 ^ (D - 1) - 1) +
        (@Finset.filter ℕ InE (Classical.decPred _)
          (Finset.Ico (10 ^ (D - 1)) (10 ^ D))).card := by
  classical
  have hpow1 : 1 ≤ 10 ^ (D - 1) := Nat.one_le_pow (D - 1) 10 (by decide)
  have hpowD : 10 ^ (D - 1) ≤ 10 ^ D := Nat.pow_le_pow_right (by decide) (by omega)
  have hsplit : Finset.Icc 1 (10 ^ D - 1) =
      Finset.Icc 1 (10 ^ (D - 1) - 1) ∪ Finset.Ico (10 ^ (D - 1)) (10 ^ D) := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (10 ^ (D - 1) - 1)) (Finset.Ico (10 ^ (D - 1)) (10 ^ D)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ico] at h2; omega
  rw [Ecount, Ecount, hsplit, Finset.filter_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro n h1 h2
  exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1

lemma Ecount_mono {X Y : ℕ} (h : X ≤ Y) : Ecount X ≤ Ecount Y := by
  classical
  rw [Ecount, Ecount]
  refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
  intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega

lemma Ecount_mid_shell_ge (D X : ℕ) (_hlo : 10 ^ D ≤ X) (hhi : X < 10 ^ (D + 1)) :
    Ecount (10 ^ D - 1) +
      (@Finset.filter ℕ InE (Classical.decPred _) (Finset.Ico (10 ^ D) (10 ^ (D + 1)))).card ≤
      Ecount X + (10 ^ (D + 1) - X) := by
  classical
  have hpow : 1 ≤ 10 ^ D := Nat.one_le_pow D 10 (by decide)
  have hsub : @Finset.filter ℕ InE (Classical.decPred _) (Finset.Icc 1 (10 ^ (D + 1) - 1)) ⊆
      @Finset.filter ℕ InE (Classical.decPred _) (Finset.Icc 1 X) ∪
        Finset.Ioc X (10 ^ (D + 1) - 1) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    by_cases hnX : n ≤ X
    · exact Or.inl ⟨⟨hn.1.1, hnX⟩, hn.2⟩
    · exact Or.inr ⟨by omega, hn.1.2⟩
  have hcard : Ecount (10 ^ (D + 1) - 1) ≤ Ecount X + (Finset.Ioc X (10 ^ (D + 1) - 1)).card := by
    calc Ecount (10 ^ (D + 1) - 1)
        ≤ (@Finset.filter ℕ InE (Classical.decPred _) (Finset.Icc 1 X) ∪
            Finset.Ioc X (10 ^ (D + 1) - 1)).card := Finset.card_le_card hsub
      _ ≤ Ecount X + (Finset.Ioc X (10 ^ (D + 1) - 1)).card := Finset.card_union_le _ _
  have hIoc : (Finset.Ioc X (10 ^ (D + 1) - 1)).card ≤ 10 ^ (D + 1) - X := by
    rw [Nat.card_Ioc]; omega
  have hsp := Ecount_split_shell (D + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hsp
  omega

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
  classical
  have hbdd_e : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun h : ℕ => digitShare (2 * h)) :=
    Filter.isBoundedUnder_of ⟨0, fun h => digitShare_nonneg (2 * h)⟩
  have hbdd_o : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun h : ℕ => digitShare (2 * h + 1)) :=
    Filter.isBoundedUnder_of ⟨0, fun h => digitShare_nonneg (2 * h + 1)⟩
  have he1 : e ≤ 1 := by
    by_contra hlt; push Not at hlt
    have hev := Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le hlt he) hbdd_e
    rw [Filter.eventually_atTop] at hev
    obtain ⟨H, hH⟩ := hev
    linarith [hH H le_rfl, digitShare_le_one (2 * H)]
  have ho1 : o ≤ 1 := by
    by_contra hlt; push Not at hlt
    have hev := Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le hlt ho) hbdd_o
    rw [Filter.eventually_atTop] at hev
    obtain ⟨H, hH⟩ := hev
    linarith [hH H le_rfl, digitShare_le_one (2 * H + 1)]
  apply le_liminf_atTop_of_eventually_ge
  · intro X
    by_cases hX : X = 0
    · simp [hX]
    · have hle : Ecount X ≤ X := by
        calc Ecount X ≤ (Finset.Icc 1 X).card := Finset.card_filter_le _ _
          _ = X := by rw [Nat.card_Icc]; omega
      have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
      rw [div_le_one hXpos]; exact_mod_cast hle
  · intro b hb
    by_cases hb0 : b ≤ 0
    · exact Filter.Eventually.of_forall fun X => le_trans hb0 (by positivity)
    push Not at hb0
    have hb_e : b < (10 * e + o) / (11 * (10 - 9 * o)) := lt_of_lt_of_le hb (min_le_left _ _)
    have hb_o : b < (10 * o + e) / (11 * (10 - 9 * e)) := lt_of_lt_of_le hb (min_le_right _ _)
    have hden_o : 0 < 11 * (10 - 9 * o) := by linarith
    have hden_e : 0 < 11 * (10 - 9 * e) := by linarith
    have hδ₁ : 0 < (10 * e + o) - b * (11 * (10 - 9 * o)) := by
      have := (lt_div_iff₀ hden_o).mp hb_e; linarith
    have hδ₂ : 0 < (10 * o + e) - b * (11 * (10 - 9 * e)) := by
      have := (lt_div_iff₀ hden_e).mp hb_o; linarith
    have hcoef_pos : 0 < 11 + 99 * b := by linarith
    let ε := min (min (e / 2) (o / 2))
      (min (((10 * e + o) - b * (11 * (10 - 9 * o))) / (2 * (11 + 99 * b)))
           (((10 * o + e) - b * (11 * (10 - 9 * e))) / (2 * (11 + 99 * b))))
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      exact lt_min (lt_min (by linarith) (by linarith))
        (lt_min (div_pos hδ₁ (by linarith)) (div_pos hδ₂ (by linarith)))
    let e' := e - ε
    let o' := o - ε
    have he'_pos : 0 < e' := by
      have : ε ≤ e / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      dsimp only [e']; linarith
    have ho'_pos : 0 < o' := by
      have : ε ≤ o / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      dsimp only [o']; linarith
    have he'_lt1 : e' < 1 := by dsimp only [e']; linarith
    have ho'_lt1 : o' < 1 := by dsimp only [o']; linarith
    let A_e := (10 * e' + o') / 11
    let A_o := (10 * o' + e') / 11
    have hδ_e : 0 < A_e - b * (10 - 9 * o') := by
      have hε1 : ε ≤ ((10 * e + o) - b * (11 * (10 - 9 * o))) / (2 * (11 + 99 * b)) :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hmul : ε * (2 * (11 + 99 * b)) ≤ (10 * e + o) - b * (11 * (10 - 9 * o)) :=
        (le_div_iff₀ (by linarith)).mp hε1
      have hid : 11 * (A_e - b * (10 - 9 * o')) =
          ((10 * e + o) - b * (11 * (10 - 9 * o))) - ε * (11 + 99 * b) := by
        dsimp only [A_e, e', o']; ring
      have hpos : 0 < ε * (11 + 99 * b) := mul_pos hε_pos hcoef_pos
      linarith
    have hδ_o : 0 < A_o - b * (10 - 9 * e') := by
      have hε2 : ε ≤ ((10 * o + e) - b * (11 * (10 - 9 * e))) / (2 * (11 + 99 * b)) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hmul : ε * (2 * (11 + 99 * b)) ≤ (10 * o + e) - b * (11 * (10 - 9 * e)) :=
        (le_div_iff₀ (by linarith)).mp hε2
      have hid : 11 * (A_o - b * (10 - 9 * e')) =
          ((10 * o + e) - b * (11 * (10 - 9 * e))) - ε * (11 + 99 * b) := by
        dsimp only [A_o, e', o']; ring
      have hpos : 0 < ε * (11 + 99 * b) := mul_pos hε_pos hcoef_pos
      linarith
    have hb_lt1 : b < 1 := by
      have hAe_lt1 : A_e < 1 := by dsimp only [A_e]; linarith
      have h10o : 1 < 10 - 9 * o' := by linarith
      have hble : b * 1 < b * (10 - 9 * o') := mul_lt_mul_of_pos_left h10o hb0
      linarith
    -- Eventually `digitShare (2h) > e'` and `digitShare (2h + 1) > o'`.
    have he'_lt : e' < e := by dsimp only [e']; linarith
    have ho'_lt : o' < o := by dsimp only [o']; linarith
    have hev_e := Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le he'_lt he) hbdd_e
    have hev_o := Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le ho'_lt ho) hbdd_o
    rw [Filter.eventually_atTop] at hev_e hev_o
    obtain ⟨H₁, hH₁⟩ := hev_e
    obtain ⟨H₂, hH₂⟩ := hev_o
    let H₀ := max 1 (max H₁ H₂)
    let D₀ := 2 * H₀
    let C : ℝ := (10 : ℝ) ^ D₀
    -- Cumulative induction at `10 ^ D - 1` for all `D ≥ D₀`.
    have hcum : ∀ D ≥ D₀,
        (Even D → A_e * (10 : ℝ) ^ D - C ≤ (Ecount (10 ^ D - 1) : ℝ)) ∧
        (Odd D → A_o * (10 : ℝ) ^ D - C ≤ (Ecount (10 ^ D - 1) : ℝ)) := by
      intro D hD
      induction D, hD using Nat.le_induction with
      | base =>
        refine ⟨fun _ => ?_, fun hodd => ?_⟩
        · have hAe_le1 : A_e ≤ 1 := by dsimp only [A_e]; linarith
          have hE0 : (0 : ℝ) ≤ (Ecount (10 ^ D₀ - 1) : ℝ) := Nat.cast_nonneg _
          have hleC : A_e * (10 : ℝ) ^ D₀ ≤ C := by
            dsimp only [C]
            calc A_e * (10 : ℝ) ^ D₀ ≤ 1 * (10 : ℝ) ^ D₀ :=
                  mul_le_mul_of_nonneg_right hAe_le1 (by positivity)
              _ = (10 : ℝ) ^ D₀ := one_mul _
          linarith
        · rcases hodd with ⟨k, hk⟩; dsimp only [D₀] at hk; omega
      | succ k hk ih =>
        have hsp := Ecount_split_shell (k + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hsp
        have hsp_r : (Ecount (10 ^ (k + 1) - 1) : ℝ) =
            (Ecount (10 ^ k - 1) : ℝ) +
              ((@Finset.filter ℕ InE (Classical.decPred _)
                (Finset.Ico (10 ^ k) (10 ^ (k + 1)))).card : ℝ) := by exact_mod_cast hsp
        refine ⟨fun hev_k1 => ?_, fun hodd_k1 => ?_⟩
        · -- `k + 1` is even (`k + 1 = 2 * h`), so `k` is odd.
          rcases hev_k1 with ⟨h, hh⟩
          have hhk : k + 1 = 2 * h := by omega
          have hH0_le : H₀ ≤ h := by dsimp only [D₀] at hk; omega
          have hsh : e' < digitShare (2 * h) := hH₁ h (le_trans (le_trans (le_max_left _ _) (le_max_right 1 _)) hH0_le)
          rw [digitShare] at hsh
          have hsub : 2 * h - 1 = k := by omega
          rw [hsub, ← hhk] at hsh
          have hden_pos : (0 : ℝ) < ((9 * 10 ^ k : ℕ) : ℝ) := by positivity
          have hcard_ge : e' * (9 * (10 : ℝ) ^ k) ≤
              ((@Finset.filter ℕ InE (Classical.decPred _)
                (Finset.Ico (10 ^ k) (10 ^ (k + 1)))).card : ℝ) := by
            have := le_of_lt ((lt_div_iff₀ hden_pos).mp hsh)
            push_cast at this; linarith
          have hk_odd : Odd k := ⟨h - 1, by omega⟩
          have hih := ih.2 hk_odd
          have hrec : A_o * (10 : ℝ) ^ k + e' * (9 * (10 : ℝ) ^ k) = A_e * (10 : ℝ) ^ (k + 1) := by
            dsimp only [A_o, A_e]; rw [pow_succ]; ring
          linarith
        · -- `k + 1` is odd (`k + 1 = 2 * h + 1`), so `k` is even.
          rcases hodd_k1 with ⟨h, hh⟩
          have hH0_le : H₀ ≤ h := by dsimp only [D₀] at hk; omega
          have hsh : o' < digitShare (2 * h + 1) := hH₂ h (le_trans (le_trans (le_max_right _ _) (le_max_right 1 _)) hH0_le)
          rw [digitShare] at hsh
          have hsub : 2 * h + 1 - 1 = k := by omega
          rw [hsub, ← hh] at hsh
          have hden_pos : (0 : ℝ) < ((9 * 10 ^ k : ℕ) : ℝ) := by positivity
          have hcard_ge : o' * (9 * (10 : ℝ) ^ k) ≤
              ((@Finset.filter ℕ InE (Classical.decPred _)
                (Finset.Ico (10 ^ k) (10 ^ (k + 1)))).card : ℝ) := by
            have := le_of_lt ((lt_div_iff₀ hden_pos).mp hsh)
            push_cast at this; linarith
          have hk_even : Even k := ⟨h, by omega⟩
          have hih := ih.1 hk_even
          have hrec : A_e * (10 : ℝ) ^ k + o' * (9 * (10 : ℝ) ^ k) = A_o * (10 : ℝ) ^ (k + 1) := by
            dsimp only [A_o, A_e]; rw [pow_succ]; ring
          linarith
    -- Pick `D₁ ≥ D₀` so `C ≤ min δ_e δ_o * 10^D` for all `D ≥ D₁`.
    let δ := min (A_e - b * (10 - 9 * o')) (A_o - b * (10 - 9 * e'))
    have hδ_pos : 0 < δ := lt_min hδ_e hδ_o
    obtain ⟨M, hM⟩ := exists_nat_gt (C / δ)
    let D₁ := max D₀ M
    rw [Filter.eventually_atTop]
    refine ⟨10 ^ D₁, fun X hX => ?_⟩
    have hXpos_nat : 0 < X := lt_of_lt_of_le (by positivity) hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hXpos_nat
    let D := Nat.log 10 X
    have hD1_le : D₁ ≤ D := by
      have : D₁ = Nat.log 10 (10 ^ D₁) := (Nat.log_pow (by decide : 1 < 10) D₁).symm
      rw [this]; exact Nat.log_mono_right hX
    have hD0_le : D₀ ≤ D := le_trans (le_max_left _ _) hD1_le
    have hM_le : M ≤ D := le_trans (le_max_right _ _) hD1_le
    have hlo : 10 ^ D ≤ X := Nat.pow_log_le_self 10 (by omega)
    have hhi : X < 10 ^ (D + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 10) X
    have hC_le_δD : C ≤ δ * (10 : ℝ) ^ D := by
      have hM_le_pow : (M : ℝ) ≤ (10 : ℝ) ^ D := by
        exact_mod_cast le_trans hM_le (nat_le_ten_pow D)
      have hdiv_lt : C / δ < (10 : ℝ) ^ D := lt_of_lt_of_le hM hM_le_pow
      rw [mul_comm]
      exact le_of_lt ((div_lt_iff₀ hδ_pos).mp hdiv_lt)
    have hmid := Ecount_mid_shell_ge D X hlo hhi
    have hmid_r : (Ecount (10 ^ D - 1) : ℝ) +
        ((@Finset.filter ℕ InE (Classical.decPred _) (Finset.Ico (10 ^ D) (10 ^ (D + 1)))).card : ℝ) ≤
        (Ecount X : ℝ) + ((10 : ℝ) ^ (D + 1) - (X : ℝ)) := by
      have hsub_r : ((10 ^ (D + 1) - X : ℕ) : ℝ) = (10 : ℝ) ^ (D + 1) - (X : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hhi)]; push_cast; rfl
      have hr : (Ecount (10 ^ D - 1) : ℝ) +
          ((@Finset.filter ℕ InE (Classical.decPred _) (Finset.Ico (10 ^ D) (10 ^ (D + 1)))).card : ℝ) ≤
          (Ecount X : ℝ) + ((10 ^ (D + 1) - X : ℕ) : ℝ) := by exact_mod_cast hmid
      linarith
    have hmono_r : (Ecount (10 ^ D - 1) : ℝ) ≤ (Ecount X : ℝ) := by
      exact_mod_cast Ecount_mono (by omega : 10 ^ D - 1 ≤ X)
    rw [le_div_iff₀ hXpos]
    rcases Nat.even_or_odd D with hevD | hoddD
    · -- Even `D = 2 * h`, next shell `D + 1 = 2 * h + 1` (odd).
      rcases hevD with ⟨h, hh⟩
      have hH0_le : H₀ ≤ h := by dsimp only [D₀] at hD0_le; omega
      have hA := (hcum D hD0_le).1 ⟨h, hh⟩
      have hsh : o' < digitShare (2 * h + 1) := hH₂ h (le_trans (le_trans (le_max_right _ _) (le_max_right 1 _)) hH0_le)
      rw [digitShare] at hsh
      have hsub1 : 2 * h + 1 - 1 = D := by omega
      have hadd1 : 2 * h + 1 = D + 1 := by omega
      rw [hsub1, hadd1] at hsh
      have hden_pos : (0 : ℝ) < ((9 * 10 ^ D : ℕ) : ℝ) := by positivity
      have hcard_ge : o' * (9 * (10 : ℝ) ^ D) ≤
          ((@Finset.filter ℕ InE (Classical.decPred _) (Finset.Ico (10 ^ D) (10 ^ (D + 1)))).card : ℝ) := by
        have := le_of_lt ((lt_div_iff₀ hden_pos).mp hsh)
        push_cast at this; linarith
      have hδ_le : δ ≤ A_e - b * (10 - 9 * o') := min_le_left _ _
      have hC_le : C ≤ (A_e - b * (10 - 9 * o')) * (10 : ℝ) ^ D :=
        le_trans hC_le_δD (mul_le_mul_of_nonneg_right hδ_le (by positivity))
      have hC_exp : C ≤ A_e * (10 : ℝ) ^ D - b * ((10 - 9 * o') * (10 : ℝ) ^ D) := by
        have hring : (A_e - b * (10 - 9 * o')) * (10 : ℝ) ^ D =
            A_e * (10 : ℝ) ^ D - b * ((10 - 9 * o') * (10 : ℝ) ^ D) := by ring
        linarith
      have hpow1 : (10 : ℝ) ^ (D + 1) = 10 * (10 : ℝ) ^ D := by rw [pow_succ]; ring
      have hmid_exp : A_e * (10 : ℝ) ^ D - C + o' * (9 * (10 : ℝ) ^ D) - (10 * (10 : ℝ) ^ D - (X : ℝ)) =
          A_e * (10 : ℝ) ^ D - C - (10 - 9 * o') * (10 : ℝ) ^ D + (X : ℝ) := by ring
      by_cases hXstar : (X : ℝ) ≤ (10 - 9 * o') * (10 : ℝ) ^ D
      · have hbX : b * (X : ℝ) ≤ b * ((10 - 9 * o') * (10 : ℝ) ^ D) :=
          mul_le_mul_of_nonneg_left hXstar (le_of_lt hb0)
        linarith
      · push Not at hXstar
        have h1b : (10 - 9 * o') * (10 : ℝ) ^ D - b * ((10 - 9 * o') * (10 : ℝ) ^ D) ≤
            (X : ℝ) - b * (X : ℝ) :=
          calc (10 - 9 * o') * (10 : ℝ) ^ D - b * ((10 - 9 * o') * (10 : ℝ) ^ D)
              = (1 - b) * ((10 - 9 * o') * (10 : ℝ) ^ D) := by ring
            _ ≤ (1 - b) * (X : ℝ) := mul_le_mul_of_nonneg_left (le_of_lt hXstar) (by linarith)
            _ = (X : ℝ) - b * (X : ℝ) := by ring
        linarith
    · -- Odd `D = 2 * h + 1`, next shell `D + 1 = 2 * (h + 1)` (even).
      rcases hoddD with ⟨h, hh⟩
      have hH0_le : H₀ ≤ h + 1 := by dsimp only [D₀] at hD0_le; omega
      have hA := (hcum D hD0_le).2 ⟨h, hh⟩
      have hsh : e' < digitShare (2 * (h + 1)) := hH₁ (h + 1) (le_trans (le_trans (le_max_left _ _) (le_max_right 1 _)) hH0_le)
      rw [digitShare] at hsh
      have hsub1 : 2 * (h + 1) - 1 = D := by omega
      have hadd1 : 2 * (h + 1) = D + 1 := by omega
      rw [hsub1, hadd1] at hsh
      have hden_pos : (0 : ℝ) < ((9 * 10 ^ D : ℕ) : ℝ) := by positivity
      have hcard_ge : e' * (9 * (10 : ℝ) ^ D) ≤
          ((@Finset.filter ℕ InE (Classical.decPred _) (Finset.Ico (10 ^ D) (10 ^ (D + 1)))).card : ℝ) := by
        have := le_of_lt ((lt_div_iff₀ hden_pos).mp hsh)
        push_cast at this; linarith
      have hδ_le : δ ≤ A_o - b * (10 - 9 * e') := min_le_right _ _
      have hC_le : C ≤ (A_o - b * (10 - 9 * e')) * (10 : ℝ) ^ D :=
        le_trans hC_le_δD (mul_le_mul_of_nonneg_right hδ_le (by positivity))
      have hC_exp : C ≤ A_o * (10 : ℝ) ^ D - b * ((10 - 9 * e') * (10 : ℝ) ^ D) := by
        have hring : (A_o - b * (10 - 9 * e')) * (10 : ℝ) ^ D =
            A_o * (10 : ℝ) ^ D - b * ((10 - 9 * e') * (10 : ℝ) ^ D) := by ring
        linarith
      have hpow1 : (10 : ℝ) ^ (D + 1) = 10 * (10 : ℝ) ^ D := by rw [pow_succ]; ring
      have hmid_exp : A_o * (10 : ℝ) ^ D - C + e' * (9 * (10 : ℝ) ^ D) - (10 * (10 : ℝ) ^ D - (X : ℝ)) =
          A_o * (10 : ℝ) ^ D - C - (10 - 9 * e') * (10 : ℝ) ^ D + (X : ℝ) := by ring
      by_cases hXstar : (X : ℝ) ≤ (10 - 9 * e') * (10 : ℝ) ^ D
      · have hbX : b * (X : ℝ) ≤ b * ((10 - 9 * e') * (10 : ℝ) ^ D) :=
          mul_le_mul_of_nonneg_left hXstar (le_of_lt hb0)
        linarith
      · push Not at hXstar
        have h1b : (10 - 9 * e') * (10 : ℝ) ^ D - b * ((10 - 9 * e') * (10 : ℝ) ^ D) ≤
            (X : ℝ) - b * (X : ℝ) :=
          calc (10 - 9 * e') * (10 : ℝ) ^ D - b * ((10 - 9 * e') * (10 : ℝ) ^ D)
              = (1 - b) * ((10 - 9 * e') * (10 : ℝ) ^ D) := by ring
            _ ≤ (1 - b) * (X : ℝ) := mul_le_mul_of_nonneg_left (le_of_lt hXstar) (by linarith)
            _ = (X : ℝ) - b * (X : ℝ) := by ring
        linarith

/-- **Theorem 2(b) (lower asymptotic density `837/281941`)**:
the lower asymptotic density of `E` is at least `837/281941` (about `0.0029687`). -/
theorem theorem2_b_lower_density :
    (837 / 281941 : ℝ) ≤ Filter.liminf (fun X : ℕ => (Ecount X : ℝ) / (X : ℝ)) Filter.atTop := by
  have h := theorem2_b_shell_floors_to_density (11435 / 100000) (1786 / 100000)
    (by norm_num) (by norm_num) theorem2_b_even_liminf theorem2_b_odd_liminf
  have hmin : (837 / 281941 : ℝ) ≤
      min ((10 * (11435 / 100000 : ℝ) + 1786 / 100000) / (11 * (10 - 9 * (1786 / 100000))))
          ((10 * (1786 / 100000 : ℝ) + 11435 / 100000) / (11 * (10 - 9 * (11435 / 100000)))) := by
    rw [le_min_iff]
    constructor <;> norm_num
  exact le_trans hmin h

end SquarePlusPalindromePositiveShare
