/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquarePlusPalindromePositiveShare.Defs
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

/-!
# Section 1: Lemmas 1.1–1.4, Theorem 1(a)–(d), and shared counting helpers

Pure-kernel proofs of Section 1 of the companion write-up (Lemmas 1.1–1.4 and
Theorem 1(a)–(d)), plus shared residue-class and palindrome-encoding lemmas
reused in `Section2.lean`.

Generated and checked by AI systems.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SquarePlusPalindromePositiveShare

/-! ### Basic arithmetic identities for `S`, `B`, and `nonSqMod11` -/

lemma B_eq_S_sq (h : ℕ) : B h = S h ^ 2 := by
  simp only [B, S]
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

lemma B_eq_pow_two_mul (h : ℕ) : B h = 10 ^ (2 * h) := by
  rw [B_eq_S_sq, S, ← pow_mul, mul_comm]

lemma S_pos (h : ℕ) : 0 < S h := by
  rw [S]; positivity

lemma B_pos (h : ℕ) : 0 < B h := by
  rw [B]; positivity

lemma B_eq_ten_mul (h : ℕ) (hh : 1 ≤ h) : B h = 10 * 10 ^ (2 * h - 1) := by
  rw [B_eq_pow_two_mul]
  have h1 : 2 * h = (2 * h - 1) + 1 := by omega
  conv_lhs => rw [h1, pow_succ, mul_comm]

lemma B_eq_two_mul (h : ℕ) (hh : 1 ≤ h) : B h = 2 * (5 * 10 ^ (2 * h - 1)) := by
  rw [B_eq_ten_mul h hh]; ring

lemma sq_mod11_not_mem_nonSqMod11 (k : ℕ) : k ^ 2 % 11 ∉ nonSqMod11 := by
  have hmod : k ^ 2 % 11 = (k % 11) ^ 2 % 11 := by
    rw [sq, sq, Nat.mul_mod]
  rw [hmod]
  have htab : ∀ a < 11, a ^ 2 % 11 ∉ nonSqMod11 := by decide
  exact htab (k % 11) (Nat.mod_lt k (by decide))

lemma nat_le_ten_pow (h : ℕ) : h ≤ 10 ^ h := by
  induction h with
  | zero => simp
  | succ n ih =>
    have : 1 ≤ 10 ^ n := Nat.one_le_pow n 10 (by decide)
    rw [pow_succ]
    omega

lemma sq_le_ten_pow (h : ℕ) : h ^ 2 ≤ 10 ^ h := by
  induction h with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => decide
    | succ m =>
      have h1 : (m + 2) ^ 2 ≤ 10 * (m + 1) ^ 2 := by
        have hsq1 : (m + 2) ^ 2 = m * m + 4 * m + 4 := by ring
        have hsq2 : 10 * (m + 1) ^ 2 = 10 * (m * m) + 20 * m + 10 := by ring
        omega
      have h2 : 10 * (m + 1) ^ 2 ≤ 10 ^ (m + 2) := by
        have hpow : 10 ^ (m + 2) = 10 * 10 ^ (m + 1) := by rw [pow_succ, mul_comm]
        rw [hpow]
        exact Nat.mul_le_mul_left 10 ih
      exact le_trans h1 h2

/-! ### Shared residue-class counting bounds modulo 11 -/

lemma card_Ico_mod11_eleven (x r : ℕ) (hr : r < 11) :
    ((Finset.Ico x (x + 11)).filter (fun k => k % 11 = r)).card = 1 := by
  let d := (r + 11 - x % 11) % 11
  have hd_lt : d < 11 := Nat.mod_lt _ (by decide)
  have hmem : x + d ∈ (Finset.Ico x (x + 11)).filter (fun k => k % 11 = r) := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    dsimp only [d]
    have hx := Nat.mod_lt x (by decide : 0 < 11)
    omega
  rw [Finset.card_eq_one]
  refine ⟨x + d, Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, ?_⟩⟩
  intro k hk
  rw [Finset.mem_filter, Finset.mem_Ico] at hk
  dsimp only [d]
  have hx := Nat.mod_lt x (by decide : 0 < 11)
  omega

lemma card_Ico_mod11_mul (x q r : ℕ) (hr : r < 11) :
    ((Finset.Ico x (x + 11 * q)).filter (fun k => k % 11 = r)).card = q := by
  induction q with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Ico x (x + 11 * (n + 1)) =
        Finset.Ico x (x + 11 * n) ∪ Finset.Ico (x + 11 * n) (x + 11 * n + 11) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint ((Finset.Ico x (x + 11 * n)).filter (fun k => k % 11 = r))
        ((Finset.Ico (x + 11 * n) (x + 11 * n + 11)).filter (fun k => k % 11 = r)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk1 hk2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj,
      ih, card_Ico_mod11_eleven _ r hr]

lemma card_Ico_mod11_ge (a b r : ℕ) (hab : a ≤ b) (hr : r < 11) :
    b - a ≤ 11 * (((Finset.Ico a b).filter (fun n => n % 11 = r)).card + 1) := by
  let q := (b - a) / 11
  have hsub : (Finset.Ico a (a + 11 * q)).filter (fun n => n % 11 = r) ⊆
      (Finset.Ico a b).filter (fun n => n % 11 = r) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
    refine ⟨⟨hn.1.1, ?_⟩, hn.2⟩
    have : 11 * q ≤ b - a := Nat.mul_div_le (b - a) 11
    omega
  have hle : q ≤ ((Finset.Ico a b).filter (fun n => n % 11 = r)).card := by
    rw [← card_Ico_mod11_mul a q r hr]
    exact Finset.card_le_card hsub
  have hrem : b - a < 11 * (q + 1) := by
    dsimp only [q]
    have := Nat.div_add_mod (b - a) 11
    have := Nat.mod_lt (b - a) (by decide : 0 < 11)
    omega
  omega

lemma card_Icc_mod11_le (k₁ k₂ a : ℕ) (hle : k₁ ≤ k₂) (ha : a < 11) :
    11 * ((Finset.Icc k₁ k₂).filter (fun k => k % 11 = a)).card ≤ (k₂ - k₁) + 11 := by
  let q := (k₂ - k₁) / 11
  have hsub : (Finset.Icc k₁ k₂).filter (fun k => k % 11 = a) ⊆
      (Finset.Ico k₁ (k₁ + 11 * (q + 1))).filter (fun k => k % 11 = a) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hk.1.1, ?_⟩, hk.2⟩
    dsimp only [q]
    have := Nat.div_add_mod (k₂ - k₁) 11
    have := Nat.mod_lt (k₂ - k₁) (by decide : 0 < 11)
    omega
  have hcard : ((Finset.Icc k₁ k₂).filter (fun k => k % 11 = a)).card ≤ q + 1 := by
    calc ((Finset.Icc k₁ k₂).filter (fun k => k % 11 = a)).card
        ≤ ((Finset.Ico k₁ (k₁ + 11 * (q + 1))).filter (fun k => k % 11 = a)).card :=
          Finset.card_le_card hsub
      _ = q + 1 := card_Ico_mod11_mul k₁ (q + 1) a ha
  have hq : 11 * q ≤ k₂ - k₁ := Nat.mul_div_le (k₂ - k₁) 11
  omega

/-- Generic root-class cardinality bound: if every `k₁ < k₂` in `K` satisfies
`D_den * k₂ < D_num + D_den * k₁`, then for every residue `a < 11`,
`11 * D_den * #{k ∈ K : k % 11 = a} ≤ D_num + 11 * D_den`. -/
lemma card_roots_mod11_le (K : Finset ℕ) (D_num D_den a : ℕ) (ha : a < 11)
    (hspan : ∀ k₁ ∈ K, ∀ k₂ ∈ K, k₁ < k₂ → D_den * k₂ < D_num + D_den * k₁) :
    11 * D_den * (K.filter (fun k => k % 11 = a)).card ≤ D_num + 11 * D_den := by
  by_cases hne : K.Nonempty
  · let k₁ := K.min' hne
    let k₂ := K.max' hne
    have hk₁ : k₁ ∈ K := Finset.min'_mem K hne
    have hk₂ : k₂ ∈ K := Finset.max'_mem K hne
    have hle : k₁ ≤ k₂ := Finset.min'_le K k₂ hk₂
    have hsub : K.filter (fun k => k % 11 = a) ⊆
        (Finset.Icc k₁ k₂).filter (fun k => k % 11 = a) := by
      intro k hk
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_Icc.mpr ⟨Finset.min'_le K k hk.1, Finset.le_max' K k hk.1⟩, hk.2⟩
    have hc : 11 * (K.filter (fun k => k % 11 = a)).card ≤ (k₂ - k₁) + 11 :=
      le_trans (Nat.mul_le_mul_left 11 (Finset.card_le_card hsub)) (card_Icc_mod11_le k₁ k₂ a hle ha)
    have hdiff : D_den * (k₂ - k₁) ≤ D_num := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · simp [heq]
      · have hs := hspan k₁ hk₁ k₂ hk₂ hlt
        rw [Nat.mul_sub]
        omega
    calc 11 * D_den * (K.filter (fun k => k % 11 = a)).card
        = D_den * (11 * (K.filter (fun k => k % 11 = a)).card) := by ring
      _ ≤ D_den * ((k₂ - k₁) + 11) := Nat.mul_le_mul_left D_den hc
      _ = D_den * (k₂ - k₁) + 11 * D_den := by ring
      _ ≤ D_num + 11 * D_den := Nat.add_le_add_right hdiff _
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Lower bound on `{n ∈ Ico a b : n % 11 ∈ nonSqMod11}`:
`5 * (b - a) ≤ 11 * card + 55`. -/
lemma card_Ico_nonSqMod11_ge (a b : ℕ) (hab : a ≤ b) :
    5 * (b - a) ≤ 11 * ((Finset.Ico a b).filter (fun n => n % 11 ∈ nonSqMod11)).card + 55 := by
  have hdecomp : ((Finset.Ico a b).filter (fun n => n % 11 ∈ nonSqMod11)).card =
      ∑ r ∈ nonSqMod11, ((Finset.Ico a b).filter (fun n => n % 11 = r)).card := by
    have hEq : (Finset.Ico a b).filter (fun n => n % 11 ∈ nonSqMod11) =
        nonSqMod11.biUnion (fun r => (Finset.Ico a b).filter (fun n => n % 11 = r)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · intro ⟨hn, hmod⟩; exact ⟨n % 11, hmod, hn, rfl⟩
      · rintro ⟨r, hr, hn, hEq⟩; exact ⟨hn, hEq ▸ hr⟩
    rw [hEq, Finset.card_biUnion]
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    rw [Finset.mem_filter] at hn₁ hn₂
    exact hne (hn₁.2.symm.trans hn₂.2)
  have hsum : ∑ r ∈ nonSqMod11, (b - a) ≤
      ∑ r ∈ nonSqMod11, (11 * ((Finset.Ico a b).filter (fun n => n % 11 = r)).card + 11) := by
    refine Finset.sum_le_sum fun r hr => ?_
    have hr11 : r < 11 := by
      have : ∀ x ∈ nonSqMod11, x < 11 := by decide
      exact this r hr
    have h := card_Ico_mod11_ge a b r hab hr11
    omega
  rw [Finset.sum_const, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const] at hsum
  have hcardN : nonSqMod11.card = 5 := by decide
  rw [hcardN, smul_eq_mul, smul_eq_mul, ← hdecomp] at hsum
  omega

/-! ### Odd-length palindrome encoding `mkOddPal` / `unmkOddPal` -/

/-- Build the odd-length palindrome digit list `L.tail.reverse ++ L` from `L`. -/
def mkOddPalDigits (L : List ℕ) : List ℕ :=
  L.tail.reverse ++ L

/-- Bijection from positive integers `m ≥ 1` to positive odd-length base-10 palindromes. -/
def mkOddPal (m : ℕ) : ℕ :=
  Nat.ofDigits 10 (mkOddPalDigits (Nat.digits 10 m))

/-- Inverse of `mkOddPal` on positive odd-length base-10 palindromes. -/
def unmkOddPal (P : ℕ) : ℕ :=
  Nat.ofDigits 10 ((Nat.digits 10 P).drop ((Nat.digits 10 P).length / 2))

lemma mkOddPalDigits_palindrome (L : List ℕ) (hL : L ≠ []) :
    (mkOddPalDigits L).Palindrome := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons d rest =>
    rw [List.Palindrome.iff_reverse_eq, mkOddPalDigits]
    simp [List.reverse_append, List.reverse_cons, List.append_assoc]

lemma digits_mkOddPal (m : ℕ) (hm : 1 ≤ m) :
    Nat.digits 10 (mkOddPal m) = mkOddPalDigits (Nat.digits 10 m) := by
  have hm0 : m ≠ 0 := by omega
  have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm0
  rw [mkOddPal]
  apply Nat.digits_ofDigits 10 (by decide)
  · intro d hd
    rw [mkOddPalDigits, List.mem_append, List.mem_reverse] at hd
    rcases hd with hd | hd
    · exact Nat.digits_lt_base (by decide) (List.mem_of_mem_tail hd)
    · exact Nat.digits_lt_base (by decide) hd
  · intro hnil
    simp only [mkOddPalDigits]
    rw [List.getLast_append_of_ne_nil (h₂ := hne)]
    exact Nat.getLast_digit_ne_zero 10 hm0

lemma mkOddPal_isPal (m : ℕ) (hm : 1 ≤ m) : IsPal (mkOddPal m) := by
  rw [IsPal, digits_mkOddPal m hm]
  exact mkOddPalDigits_palindrome _ (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))

lemma digits_mkOddPal_length (m : ℕ) (hm : 1 ≤ m) :
    (Nat.digits 10 (mkOddPal m)).length = 2 * (Nat.digits 10 m).length - 1 := by
  have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  rw [digits_mkOddPal m hm, mkOddPalDigits, List.length_append, List.length_reverse, List.length_tail]
  have hpos : 0 < (Nat.digits 10 m).length := List.length_pos_iff.mpr hne
  omega

lemma mkOddPal_odd_length (m : ℕ) (hm : 1 ≤ m) :
    Odd (Nat.digits 10 (mkOddPal m)).length := by
  have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hpos : 0 < (Nat.digits 10 m).length := List.length_pos_iff.mpr hne
  rw [digits_mkOddPal_length m hm]
  exact ⟨(Nat.digits 10 m).length - 1, by omega⟩

lemma mkOddPal_pos (m : ℕ) (hm : 1 ≤ m) : 1 ≤ mkOddPal m := by
  by_contra h
  have h0 : mkOddPal m = 0 := by omega
  have hodd := mkOddPal_odd_length m hm
  rw [h0, Nat.digits_zero, List.length_nil] at hodd
  exact Nat.not_odd_zero hodd

lemma unmkOddPal_mkOddPal (m : ℕ) (hm : 1 ≤ m) : unmkOddPal (mkOddPal m) = m := by
  have hm0 : m ≠ 0 := by omega
  have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm0
  cases hD : Nat.digits 10 m with
  | nil => exact (hne hD).elim
  | cons d rest =>
    rw [unmkOddPal, digits_mkOddPal m hm, hD, mkOddPalDigits, List.tail_cons]
    have hlen : (rest.reverse ++ d :: rest).length / 2 = rest.reverse.length := by
      simp only [List.length_append, List.length_reverse, List.length_cons]
      omega
    rw [hlen, List.drop_left, ← hD, Nat.ofDigits_digits]

lemma digits_unmkOddPal (P : ℕ) (hP1 : 1 ≤ P) (hodd : Odd (Nat.digits 10 P).length) :
    Nat.digits 10 (unmkOddPal P) = (Nat.digits 10 P).drop ((Nat.digits 10 P).length / 2) := by
  rcases hodd with ⟨j, hj⟩
  have hP0 : P ≠ 0 := by omega
  have hdiv : (Nat.digits 10 P).length / 2 = j := by omega
  rw [unmkOddPal, hdiv]
  apply Nat.digits_ofDigits 10 (by decide)
  · intro d hd
    exact Nat.digits_lt_base (by decide) (List.mem_of_mem_drop hd)
  · intro hnil
    have hEq : (Nat.digits 10 P).take j ++ (Nat.digits 10 P).drop j = Nat.digits 10 P :=
      List.take_append_drop j (Nat.digits 10 P)
    have hgl : ((Nat.digits 10 P).drop j).getLast hnil =
        (Nat.digits 10 P).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hP0) := by
      have hne_app : (Nat.digits 10 P).take j ++ (Nat.digits 10 P).drop j ≠ [] :=
        hEq.symm ▸ Nat.digits_ne_nil_iff_ne_zero.mpr hP0
      have := List.getLast_append_of_ne_nil hne_app hnil
      rw [← this]
      simp [hEq]
    rw [hgl]
    exact Nat.getLast_digit_ne_zero 10 hP0

lemma unmkOddPal_pos (P : ℕ) (hP1 : 1 ≤ P) (hodd : Odd (Nat.digits 10 P).length) :
    1 ≤ unmkOddPal P := by
  by_contra h
  have h0 : unmkOddPal P = 0 := by omega
  have hd := digits_unmkOddPal P hP1 hodd
  rw [h0, Nat.digits_zero] at hd
  have hlen := congrArg List.length hd
  rcases hodd with ⟨j, hj⟩
  simp only [List.length_nil, List.length_drop, hj] at hlen
  omega

lemma mkOddPal_unmkOddPal (P : ℕ) (hP1 : 1 ≤ P) (hpal : IsPal P)
    (hodd : Odd (Nat.digits 10 P).length) :
    mkOddPal (unmkOddPal P) = P := by
  have hun1 : 1 ≤ unmkOddPal P := unmkOddPal_pos P hP1 hodd
  have hDrev : (Nat.digits 10 P).reverse = Nat.digits 10 P :=
    List.Palindrome.reverse_eq hpal
  rcases hodd with ⟨j, hj⟩
  have hdiv : (Nat.digits 10 P).length / 2 = j := by omega
  have hdigits : Nat.digits 10 (mkOddPal (unmkOddPal P)) = Nat.digits 10 P := by
    rw [digits_mkOddPal _ hun1, digits_unmkOddPal P hP1 ⟨j, hj⟩, hdiv, mkOddPalDigits]
    apply List.ext_getElem
    · simp only [List.length_append, List.length_reverse, List.length_tail, List.length_drop, hj]
      omega
    · intro i hi1 hi2
      have hlen_tail : (((Nat.digits 10 P).drop j).tail).length = j := by
        rw [List.length_tail, List.length_drop, hj]; omega
      by_cases hij : i < j
      · have hij' : i < (((Nat.digits 10 P).drop j).tail.reverse).length := by
          rw [List.length_reverse, hlen_tail]; exact hij
        rw [List.getElem_append_left hij', List.getElem_reverse]
        have hdrop_tail : ((Nat.digits 10 P).drop j).tail = (Nat.digits 10 P).drop (j + 1) := by
          rw [List.tail_drop]
        simp only [hdrop_tail, List.getElem_drop]
        have hidx : j + 1 + (((Nat.digits 10 P).drop (j + 1)).length - 1 - i) =
            (Nat.digits 10 P).length - 1 - i := by
          rw [List.length_drop, hj]; omega
        have hrev_i : (Nat.digits 10 P).reverse[i]'(by rw [List.length_reverse]; exact hi2) =
            (Nat.digits 10 P)[i]'hi2 := by
          simp [hDrev]
        rw [List.getElem_reverse] at hrev_i
        convert hrev_i using 2
      · have hij' : (((Nat.digits 10 P).drop j).tail.reverse).length ≤ i := by
          rw [List.length_reverse, hlen_tail]; omega
        rw [List.getElem_append_right hij', List.getElem_drop]
        congr 1
        rw [List.length_reverse, hlen_tail]
        omega
  rw [← Nat.ofDigits_digits 10 (mkOddPal (unmkOddPal P)), hdigits, Nat.ofDigits_digits]

/-! ### Section 1 main theorems (Lemmas 1.1–1.4 and Theorem 1(a)–(d)) -/

/-- **Lemma 1.1**: every base-10 palindrome of even length is divisible by 11. -/
theorem lemma1_1_even_pal_dvd_11 (P : ℕ) (hP : IsPal P)
    (heven : Even (Nat.digits 10 P).length) : 11 ∣ P :=
  Nat.eleven_dvd_of_palindrome hP heven

/-- Helper: any representation `k^2 + P = n` with `n < B h` and `n % 11 ∈ nonSqMod11`
forces `P` to be a positive odd-length palindrome with `10 * P < B h`. -/
lemma eligible_pal_of_lt_B (h n k P : ℕ) (hh : 1 ≤ h)
    (hhi : n < B h) (hmod : n % 11 ∈ nonSqMod11) (hP : IsPal P) (hsum : k ^ 2 + P = n) :
    Odd (Nat.digits 10 P).length ∧ 1 ≤ P ∧ 10 * P < B h := by
  have hodd : Odd (Nat.digits 10 P).length := by
    rw [← Nat.not_even_iff_odd]
    intro heven
    have hdvd : 11 ∣ P := lemma1_1_even_pal_dvd_11 P hP heven
    have hrem : n % 11 = k ^ 2 % 11 := by
      rw [← hsum]
      rcases hdvd with ⟨q, rfl⟩
      omega
    rw [hrem] at hmod
    exact sq_mod11_not_mem_nonSqMod11 k hmod
  have hP1 : 1 ≤ P := by
    by_contra h0
    have hP0 : P = 0 := by omega
    rw [hP0, Nat.digits_zero, List.length_nil] at hodd
    exact Nat.not_odd_zero hodd
  have hPlt : 10 * P < B h := by
    have hPn : P < 10 ^ (2 * h) := by
      rw [← B_eq_pow_two_mul]; omega
    have hlen_le : (Nat.digits 10 P).length ≤ 2 * h :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) P).mpr hPn
    have hlen_ne : (Nat.digits 10 P).length ≠ 2 * h := by
      intro heq
      rw [heq] at hodd
      rcases hodd with ⟨m, hm⟩
      omega
    have hlen_lt : (Nat.digits 10 P).length ≤ 2 * h - 1 := by omega
    have hP_small : P < 10 ^ (2 * h - 1) :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) P).mp hlen_lt
    rw [B_eq_ten_mul h hh]
    omega
  exact ⟨hodd, hP1, hPlt⟩

/-- **Lemma 1.2 (structure)**: any palindrome `P` occurring in a representation `n = k^2 + P`
of an upper-strip element with `n mod 11 ∈ N` has odd length, `1 ≤ P < B/10`, and
`B/2 - P ≤ k^2 < B - P`. -/
theorem lemma1_2_eligible_pal (h n k P : ℕ) (hh : 1 ≤ h)
    (hlo : B h ≤ 2 * n) (hhi : n < B h) (hmod : n % 11 ∈ nonSqMod11)
    (hP : IsPal P) (hsum : k ^ 2 + P = n) :
    Odd (Nat.digits 10 P).length ∧ 1 ≤ P ∧ 10 * P < B h ∧
      B h ≤ 2 * (k ^ 2 + P) ∧ k ^ 2 + P < B h := by
  have ⟨hodd, hP1, hPlt⟩ := eligible_pal_of_lt_B h n k P hh hhi hmod hP hsum
  exact ⟨hodd, hP1, hPlt, by omega, by omega⟩

/-- The set of eligible positive odd-length palindromes strictly below `B(h)/10`. -/
noncomputable def eligiblePals (h : ℕ) : Finset ℕ :=
  @Finset.filter ℕ
    (fun P => 10 * P < B h ∧ IsPal P ∧ 1 ≤ P ∧ Odd (Nat.digits 10 P).length)
    (Classical.decPred _) (Finset.range (B h))

/-- **Lemma 1.2 (count)**: for every `h ≥ 1`, there are exactly `S(h) - 1` eligible
positive odd-length palindromes strictly below `B(h)/10`. -/
theorem lemma1_2_eligible_count (h : ℕ) (hh : 1 ≤ h) :
    (@Finset.filter ℕ
      (fun P => 10 * P < B h ∧ IsPal P ∧ 1 ≤ P ∧ Odd (Nat.digits 10 P).length)
      (Classical.decPred _) (Finset.range (B h))).card + 1 =
      S h := by
  classical
  have hbij : (@Finset.filter ℕ
      (fun P => 10 * P < B h ∧ IsPal P ∧ 1 ≤ P ∧ Odd (Nat.digits 10 P).length)
      (Classical.decPred _) (Finset.range (B h))).card =
      (Finset.Ico 1 (S h)).card := by
    symm
    refine Finset.card_bij (fun m _ => mkOddPal m) ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Ico] at hm
      have hlen_m : (Nat.digits 10 m).length ≤ h :=
        (Nat.digits_length_le_iff (by decide : 1 < 10) m).mpr hm.2
      have hlen_P : (Nat.digits 10 (mkOddPal m)).length ≤ 2 * h - 1 := by
        rw [digits_mkOddPal_length m hm.1]
        omega
      have hPlt : mkOddPal m < 10 ^ (2 * h - 1) :=
        (Nat.digits_length_le_iff (by decide : 1 < 10) _).mp hlen_P
      have h10P : 10 * mkOddPal m < B h := by
        rw [B_eq_ten_mul h hh]; omega
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, h10P, mkOddPal_isPal m hm.1, mkOddPal_pos m hm.1, mkOddPal_odd_length m hm.1⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_Ico] at hm₁ hm₂
      have h1 := unmkOddPal_mkOddPal m₁ hm₁.1
      have h2 := unmkOddPal_mkOddPal m₂ hm₂.1
      rw [← h1, ← h2, heq]
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_range] at hP
      rcases hP with ⟨_, h10P, hpal, hP1, hodd⟩
      refine ⟨unmkOddPal P, ?_, mkOddPal_unmkOddPal P hP1 hpal hodd⟩
      rw [Finset.mem_Ico]
      refine ⟨unmkOddPal_pos P hP1 hodd, ?_⟩
      have hPlt : P < 10 ^ (2 * h - 1) := by
        rw [B_eq_ten_mul h hh] at h10P; omega
      have hlen_P : (Nat.digits 10 P).length ≤ 2 * h - 1 :=
        (Nat.digits_length_le_iff (by decide : 1 < 10) P).mpr hPlt
      have hlen_m : (Nat.digits 10 (unmkOddPal P)).length ≤ h := by
        rw [digits_unmkOddPal P hP1 hodd, List.length_drop]
        omega
      exact (Nat.digits_length_le_iff (by decide : 1 < 10) _).mp hlen_m
  rw [hbij, Nat.card_Ico]
  have hS1 : 1 ≤ S h := S_pos h
  omega

/-- **Lemma 1.3 (root span, square-root-free)**: for natural numbers `s, P, k₁, k₂` with
`10 * P < s^2`, if `k₁ < k₂` satisfy `s^2 ≤ 2 * (k₁^2 + P)` and `k₂^2 + P < s^2`, then
`60 * k₂ < 19 * s + 60 * k₁`. -/
theorem lemma1_3_root_span (s P k₁ k₂ : ℕ) (hP : 10 * P < s ^ 2)
    (h1 : s ^ 2 ≤ 2 * (k₁ ^ 2 + P)) (h2 : k₂ ^ 2 + P < s ^ 2) (hlt : k₁ < k₂) :
    60 * k₂ < 19 * s + 60 * k₁ := by
  have _ := hlt
  by_contra hge
  push Not at hge
  have hs : 0 < s := by
    by_contra hs0
    have : s = 0 := by omega
    subst this
    omega
  have hk1_sq : 2 * s ^ 2 < 5 * k₁ ^ 2 := by nlinarith
  have hdiff : 2 * k₂ ^ 2 < s ^ 2 + 2 * k₁ ^ 2 := by nlinarith
  have hsq : (19 * s + 60 * k₁) ^ 2 ≤ (60 * k₂) ^ 2 := Nat.pow_le_pow_left hge 2
  have hlin : 4560 * s * k₁ < 2878 * s ^ 2 := by nlinarith
  have hlin' : 4560 * k₁ < 2878 * s := by nlinarith
  have hsq' : (4560 * k₁) ^ 2 < (2878 * s) ^ 2 := by nlinarith
  nlinarith

/-- **Lemma 1.4 (table)**: `(g_0, ..., g_10) = (0, 6, 5, 6, 6, 6, 5, 5, 5, 6, 5)`. -/
theorem lemma1_4_root_classes_table :
    (List.range 11).map rootClassesMod11 = [0, 6, 5, 6, 6, 6, 5, 5, 5, 6, 5] := by
  decide

lemma rootClassesMod11_mod (r : ℕ) : rootClassesMod11 r = rootClassesMod11 (r % 11) := by
  unfold rootClassesMod11
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range]
  have hmod : (a ^ 2 + r) % 11 = (a ^ 2 + r % 11) % 11 := by omega
  rw [hmod]

/-- **Lemma 1.4 (bound)**: `g_r ≤ 6` for every `r`. -/
theorem lemma1_4_root_classes_le (r : ℕ) : rootClassesMod11 r ≤ 6 := by
  rw [rootClassesMod11_mod]
  have htab : ∀ x < 11, rootClassesMod11 x ≤ 6 := by decide
  exact htab (r % 11) (Nat.mod_lt r (by decide))

lemma sum_rootClassesMod11 : ∑ r ∈ Finset.range 11, rootClassesMod11 r = 55 := by
  decide

/-- **Theorem 1(a)**: for every `h ≥ 1`, the upper strip `[B/2, B)` contains at least
`(3/55) B - (641/110) S + 1` elements of `E` with residue modulo 11 in `N`. -/
theorem theorem1_a (h : ℕ) (hh : 1 ≤ h) :
    6 * B h + 110 ≤ 110 * (upperStripE h).card + 641 * S h := by
  classical
  let halfB := 5 * 10 ^ (2 * h - 1)
  have hB2 : B h = 2 * halfB := B_eq_two_mul h hh
  let T := (Finset.Ico halfB (B h)).filter (fun n => n % 11 ∈ nonSqMod11)
  have hT_card : 5 * B h ≤ 22 * T.card + 110 := by
    have hge := card_Ico_nonSqMod11_ge halfB (B h) (by omega)
    have hsub : B h - halfB = halfB := by omega
    rw [hsub] at hge
    change 5 * halfB ≤ 11 * T.card + 55 at hge
    omega
  have hhalf_pos : 0 < halfB := by dsimp only [halfB]; positivity
  have hTE_eq : @Finset.filter ℕ InE (Classical.decPred _) T = upperStripE h := by
    ext n
    simp only [T, upperStripE, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨hlo, hhi⟩, hmod⟩, hE⟩
      exact ⟨hhi, by omega, hmod, hE⟩
    · rintro ⟨hhi, hlo, hmod, hE⟩
      exact ⟨⟨⟨by omega, hhi⟩, hmod⟩, hE⟩
  have hT_split : T.card = (upperStripE h).card +
      (@Finset.filter ℕ InR (Classical.decPred _) T).card := by
    rw [← hTE_eq]
    have hdisj : Disjoint (@Finset.filter ℕ InE (Classical.decPred _) T)
        (@Finset.filter ℕ InR (Classical.decPred _) T) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact h1.2.2 h2.2
    have hunion : T = @Finset.filter ℕ InE (Classical.decPred _) T ∪
        @Finset.filter ℕ InR (Classical.decPred _) T := by
      ext n
      simp only [Finset.mem_union, Finset.mem_filter, InE]
      constructor
      · intro hn
        by_cases hR : InR n
        · exact Or.inr ⟨hn, hR⟩
        · have hn_pos : 0 < n := by
            rw [Finset.mem_filter, Finset.mem_Ico] at hn; omega
          exact Or.inl ⟨hn, hn_pos, hR⟩
      · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
    conv_lhs => rw [hunion]
    exact Finset.card_union_of_disjoint hdisj
  -- Bound `|T ∩ R|` via injective assignment `n ↦ (P, k)` into eligible pairs
  let TR := @Finset.filter ℕ InR (Classical.decPred _) T
  let rootsOf (P : ℕ) : Finset ℕ :=
    (Finset.range (S h)).filter
      (fun k => B h ≤ 2 * (k ^ 2 + P) ∧ k ^ 2 + P < B h ∧ (k ^ 2 + P) % 11 ∈ nonSqMod11)
  let pairs := (eligiblePals h).sigma rootsOf
  have hTR_le : TR.card ≤ pairs.card := by
    have hex : ∀ n ∈ TR, ∃ p ∈ pairs, p.2 ^ 2 + p.1 = n := by
      intro n hn
      rw [Finset.mem_filter] at hn
      rcases hn with ⟨hnT, ⟨k, P, hP, hsum⟩⟩
      rw [Finset.mem_filter, Finset.mem_Ico] at hnT
      rcases hnT with ⟨⟨hlo, hhi⟩, hmod⟩
      have hlem := lemma1_2_eligible_pal h n k P hh (by omega) hhi hmod hP hsum
      have hklt : k < S h := by
        have hksq : k ^ 2 < S h ^ 2 := by rw [← B_eq_S_sq]; omega
        by_contra hkge
        push Not at hkge
        have := Nat.pow_le_pow_left hkge 2
        omega
      have hPltB : P < B h := by have := hlem.2.2.1; omega
      refine ⟨⟨P, k⟩, ?_, hsum⟩
      rw [Finset.mem_sigma]
      refine ⟨?_, ?_⟩
      · simp only [eligiblePals, Finset.mem_filter, Finset.mem_range]
        exact ⟨hPltB, hlem.2.2.1, hP, hlem.2.1, hlem.1⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨hklt, hlem.2.2.2.1, hlem.2.2.2.2, hsum.symm ▸ hmod⟩
    choose f hf_mem hf_eq using hex
    have hinj : ∀ n₁ (h₁ : n₁ ∈ TR) n₂ (h₂ : n₂ ∈ TR), f n₁ h₁ = f n₂ h₂ → n₁ = n₂ := by
      intro n₁ h₁ n₂ h₂ heq
      rw [← hf_eq n₁ h₁, ← hf_eq n₂ h₂, heq]
    exact Finset.card_le_card_of_injOn (fun n => if hn : n ∈ TR then f n hn else ⟨0, 0⟩)
      (fun n hn => by
        have hn' : n ∈ TR := Finset.mem_coe.mp hn
        simp only [hn', ↓reduceDIte]
        exact Finset.mem_coe.mpr (hf_mem n hn'))
      (fun n₁ h₁ n₂ h₂ heq => by
        have h₁' : n₁ ∈ TR := Finset.mem_coe.mp h₁
        have h₂' : n₂ ∈ TR := Finset.mem_coe.mp h₂
        simp only [h₁', h₂', ↓reduceDIte] at heq
        exact hinj n₁ h₁' n₂ h₂' heq)
  -- Bound each fiber `rootsOf P`
  have hfiber : ∀ P ∈ eligiblePals h, 110 * (rootsOf P).card ≤ 19 * S h + 660 := by
    intro P hP
    simp only [eligiblePals, Finset.mem_filter] at hP
    let allowedA := (Finset.range 11).filter (fun a => (a ^ 2 + P % 11) % 11 ∈ nonSqMod11)
    have hsplit : rootsOf P =
        allowedA.biUnion (fun a => (rootsOf P).filter (fun k => k % 11 = a)) := by
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, allowedA]
      constructor
      · intro hk
        refine ⟨k % 11, ⟨Nat.mod_lt k (by decide), ?_⟩, hk, rfl⟩
        rw [Finset.mem_filter] at hk
        have hmod : ((k % 11) ^ 2 + P % 11) % 11 = (k ^ 2 + P) % 11 := by
          have h1 : (k % 11) ^ 2 % 11 = k ^ 2 % 11 := by
            simp [sq, Nat.mul_mod]
          omega
        rw [hmod]
        exact hk.2.2.2
      · rintro ⟨a, _, hk, _⟩
        exact hk
    have hcard_roots : (rootsOf P).card =
        ∑ a ∈ allowedA, ((rootsOf P).filter (fun k => k % 11 = a)).card := by
      conv_lhs => rw [hsplit]
      rw [Finset.card_biUnion]
      intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      rw [Finset.mem_filter] at hk₁ hk₂
      exact hne (hk₁.2.symm.trans hk₂.2)
    have hper_a : ∀ a ∈ allowedA,
        660 * ((rootsOf P).filter (fun k => k % 11 = a)).card ≤ 19 * S h + 660 := by
      intro a ha
      have ha11 : a < 11 := (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      have hbound := card_roots_mod11_le (rootsOf P) (19 * S h) 60 a ha11 (by
        intro k₁ hk₁ k₂ hk₂ hlt
        rw [Finset.mem_filter] at hk₁ hk₂
        have hP_lt : 10 * P < S h ^ 2 := by rw [← B_eq_S_sq]; exact hP.2.1
        have h1 : S h ^ 2 ≤ 2 * (k₁ ^ 2 + P) := by rw [← B_eq_S_sq]; exact hk₁.2.1
        have h2 : k₂ ^ 2 + P < S h ^ 2 := by rw [← B_eq_S_sq]; exact hk₂.2.2.1
        exact lemma1_3_root_span (S h) P k₁ k₂ hP_lt h1 h2 hlt)
      linarith
    have hsum_le : 660 * (rootsOf P).card ≤ allowedA.card * (19 * S h + 660) := by
      rw [hcard_roots, Finset.mul_sum]
      calc ∑ a ∈ allowedA, 660 * ((rootsOf P).filter (fun k => k % 11 = a)).card
          ≤ ∑ _a ∈ allowedA, (19 * S h + 660) := Finset.sum_le_sum hper_a
        _ = allowedA.card * (19 * S h + 660) := by rw [Finset.sum_const, smul_eq_mul]
    have hA_le : allowedA.card ≤ 6 := lemma1_4_root_classes_le (P % 11)
    have hmul : allowedA.card * (19 * S h + 660) ≤ 6 * (19 * S h + 660) :=
      Nat.mul_le_mul_right _ hA_le
    omega
  have hpairs_le : 110 * pairs.card ≤ (eligiblePals h).card * (19 * S h + 660) := by
    rw [Finset.card_sigma, Finset.mul_sum]
    calc ∑ P ∈ eligiblePals h, 110 * (rootsOf P).card
        ≤ ∑ _P ∈ eligiblePals h, (19 * S h + 660) := Finset.sum_le_sum hfiber
      _ = (eligiblePals h).card * (19 * S h + 660) := by rw [Finset.sum_const, smul_eq_mul]
  have helig : (eligiblePals h).card + 1 = S h := lemma1_2_eligible_count h hh
  have hBsq : B h = S h ^ 2 := B_eq_S_sq h
  have hTR110 : 110 * TR.card ≤ 110 * pairs.card := Nat.mul_le_mul_left 110 hTR_le
  nlinarith

/-- **Theorem 1(b) (`ℕ` step form)**: for `h ≥ 1` and `100^h ≤ X`,
`110 * |E ∩ [1, X]| + 641 * 10^h ≥ 6 * 100^h + 110`. -/
theorem theorem1_b_nat (h X : ℕ) (hh : 1 ≤ h) (hX : B h ≤ X) :
    6 * B h + 110 ≤ 110 * Ecount X + 641 * S h := by
  have hsub : upperStripE h ⊆ @Finset.filter ℕ InE (Classical.decPred _) (Finset.Icc 1 X) := by
    intro n hn
    simp only [upperStripE, Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hn.2.2.2.1, by omega⟩, hn.2.2.2⟩
  have hcard : (upperStripE h).card ≤ Ecount X := Finset.card_le_card hsub
  have h1a := theorem1_a h hh
  omega

/-- **Theorem 1(b) (`ℝ` smooth form)**: for every real `X ≥ 100`,
`|E ∩ [1, ⌊X⌋]| ≥ (3/5500) X - (641/110) √X + 1`. -/
theorem theorem1_b_real (X : ℝ) (hX : 100 ≤ X) :
    (3 / 5500 : ℝ) * X - (641 / 110 : ℝ) * Real.sqrt X + 1 ≤ (Ecount ⌊X⌋₊ : ℝ) := by
  let N := ⌊X⌋₊
  have hN100 : 100 ≤ N := Nat.le_floor (by exact_mod_cast hX)
  have hNpos : N ≠ 0 := by omega
  let h := Nat.log 100 N
  have hh1 : 1 ≤ h := by
    have : 1 = Nat.log 100 100 := by decide
    rw [this]
    exact Nat.log_mono_right hN100
  have hBN : B h ≤ N := by
    rw [B]
    exact Nat.pow_log_le_self 100 hNpos
  have hNlt : N < 100 * B h := by
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 100) N
    rw [pow_succ'] at hlt
    exact hlt
  have hX_lt : X < 100 * (B h : ℝ) := by
    have h1 : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
    have h2 : (N : ℝ) + 1 ≤ (100 * B h : ℕ) := by exact_mod_cast hNlt
    push_cast at h2
    linarith
  have hS_le : (S h : ℝ) ≤ Real.sqrt X := by
    apply Real.le_sqrt_of_sq_le
    have hB_le_N : (B h : ℝ) ≤ (N : ℝ) := by exact_mod_cast hBN
    have hN_le_X : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
    have hsq : ((S h : ℝ)) ^ 2 = (B h : ℝ) := by
      exact_mod_cast (B_eq_S_sq h).symm
    linarith
  have hnat : (6 * (B h : ℝ) + 110 : ℝ) ≤ 110 * (Ecount N : ℝ) + 641 * (S h : ℝ) := by
    exact_mod_cast theorem1_b_nat h N hh1 hBN
  linarith

/-! ### Shared `liminf` helper (no extra Topology imports) -/

/-- If `u : ℕ → ℝ` is bounded above by `1` everywhere and eventually `≥ b` for every `b < c`,
then `c ≤ Filter.liminf u Filter.atTop`. -/
lemma le_liminf_atTop_of_eventually_ge (u : ℕ → ℝ) (c : ℝ)
    (hle1 : ∀ n : ℕ, u n ≤ 1)
    (hevent : ∀ b : ℝ, b < c → ∀ᶠ n in Filter.atTop, b ≤ u n) :
    c ≤ Filter.liminf u Filter.atTop := by
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u :=
    Filter.IsCoboundedUnder.of_frequently_le (a := 1)
      (Filter.Eventually.frequently (Filter.Eventually.of_forall hle1))
  by_contra hlt
  push Not at hlt
  let b := (Filter.liminf u Filter.atTop + c) / 2
  have hbc : b < c := by dsimp only [b]; linarith
  have hbl : Filter.liminf u Filter.atTop < b := by dsimp only [b]; linarith
  have hge : b ≤ Filter.liminf u Filter.atTop :=
    Filter.le_liminf_of_le hcob (hevent b hbc)
  linarith

lemma digitShare_le_one (D : ℕ) : digitShare D ≤ 1 := by
  classical
  rw [digitShare]
  by_cases hD : D = 0
  · subst hD
    have hcard : (@Finset.filter ℕ InE (Classical.decPred _)
        (Finset.Ico (10 ^ (0 - 1)) (10 ^ 0))).card = 0 := by
      simp
    rw [hcard]
    norm_num
  · have hsub : (@Finset.filter ℕ InE (Classical.decPred _)
        (Finset.Ico (10 ^ (D - 1)) (10 ^ D))).card ≤ 9 * 10 ^ (D - 1) := by
      calc (@Finset.filter ℕ InE (Classical.decPred _)
              (Finset.Ico (10 ^ (D - 1)) (10 ^ D))).card
          ≤ (Finset.Ico (10 ^ (D - 1)) (10 ^ D)).card := Finset.card_filter_le _ _
        _ = 10 ^ D - 10 ^ (D - 1) := Nat.card_Ico _ _
        _ = 9 * 10 ^ (D - 1) := by
            have hpow : 10 ^ D = 10 * 10 ^ (D - 1) := by
              have h1 : D = (D - 1) + 1 := by omega
              conv_lhs => rw [h1, pow_succ, mul_comm]
            omega
    have hden_pos : (0 : ℝ) < ((9 * 10 ^ (D - 1) : ℕ) : ℝ) := by positivity
    rw [div_le_one hden_pos]
    exact_mod_cast hsub

/-- **Theorem 1(c)**: the lower density of `E` is at least `3/5500`. -/
theorem theorem1_c :
    (3 / 5500 : ℝ) ≤ Filter.liminf (fun X : ℕ => (Ecount X : ℝ) / (X : ℝ)) Filter.atTop := by
  classical
  apply le_liminf_atTop_of_eventually_ge
  · intro X
    by_cases hX : X = 0
    · simp [hX]
    · have hle : Ecount X ≤ X := by
        calc Ecount X ≤ (Finset.Icc 1 X).card := Finset.card_filter_le _ _
          _ = X := by rw [Nat.card_Icc]; omega
      have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
      rw [div_le_one hXpos]
      exact_mod_cast hle
  · intro b hb
    have hε : 0 < (3 / 5500 : ℝ) - b := by linarith
    obtain ⟨M, hM⟩ := exists_nat_gt ((641 / 110 : ℝ) / ((3 / 5500 : ℝ) - b))
    rw [Filter.eventually_atTop]
    refine ⟨max 100 (M ^ 2 + 1), fun X hX => ?_⟩
    have hX100 : (100 : ℝ) ≤ (X : ℝ) := by
      have : 100 ≤ X := le_trans (le_max_left _ _) hX
      exact_mod_cast this
    have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
    have h1b := theorem1_b_real (X : ℝ) hX100
    rw [Nat.floor_natCast] at h1b
    have hM_le_sqrt : (M : ℝ) ≤ Real.sqrt (X : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      have hXM : M ^ 2 ≤ X := by
        have := le_trans (le_max_right _ _) hX; omega
      exact_mod_cast hXM
    have hsqrt_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXpos
    have hdiv_lt : (641 / 110 : ℝ) / ((3 / 5500 : ℝ) - b) < Real.sqrt (X : ℝ) :=
      lt_of_lt_of_le hM hM_le_sqrt
    have herr : (641 / 110 : ℝ) < Real.sqrt (X : ℝ) * ((3 / 5500 : ℝ) - b) :=
      (div_lt_iff₀ hε).mp hdiv_lt
    have herr_mul : (641 / 110 : ℝ) * Real.sqrt (X : ℝ) <
        ((3 / 5500 : ℝ) - b) * (X : ℝ) := by
      have h1 := mul_lt_mul_of_pos_right herr hsqrt_pos
      have hsq : Real.sqrt (X : ℝ) * ((3 / 5500 : ℝ) - b) * Real.sqrt (X : ℝ) =
          ((3 / 5500 : ℝ) - b) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
      rw [hsq, Real.mul_self_sqrt (le_of_lt hXpos)] at h1
      exact h1
    rw [le_div_iff₀ hXpos]
    linarith

/-- For `h ≥ 1`, the `2h`-digit shell filter equals `shellE h`. -/
lemma shellE_eq_Ico_filter (h : ℕ) (hh : 1 ≤ h) :
    shellE h = @Finset.filter ℕ InE (Classical.decPred _)
      (Finset.Ico (10 ^ (2 * h - 1)) (10 ^ (2 * h))) := by
  classical
  ext n
  simp only [shellE, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  rw [B_eq_pow_two_mul]
  have h10 : 10 ^ (2 * h) = 10 * 10 ^ (2 * h - 1) := by
    rw [← B_eq_pow_two_mul, B_eq_ten_mul h hh]
  constructor
  · rintro ⟨hhi, hlo, hE⟩
    exact ⟨⟨by omega, hhi⟩, hE⟩
  · rintro ⟨⟨hlo, hhi⟩, hE⟩
    exact ⟨hhi, by omega, hE⟩

/-- **Theorem 1(d)**: the `liminf`, over even `D`, of the share of `D`-digit integers in `E`
is at least `2/33`. -/
theorem theorem1_d :
    (2 / 33 : ℝ) ≤ Filter.liminf (fun h : ℕ => digitShare (2 * h)) Filter.atTop := by
  classical
  apply le_liminf_atTop_of_eventually_ge
  · intro h; exact digitShare_le_one (2 * h)
  · intro b hb
    have hε : 0 < (2 / 33 : ℝ) - b := by linarith
    obtain ⟨M, hM⟩ := exists_nat_gt ((641 / 99 : ℝ) / ((2 / 33 : ℝ) - b))
    rw [Filter.eventually_atTop]
    refine ⟨max 1 M, fun h hh => ?_⟩
    have hh1 : 1 ≤ h := le_trans (le_max_left _ _) hh
    have hMh : M ≤ h := le_trans (le_max_right _ _) hh
    rw [digitShare, ← shellE_eq_Ico_filter h hh1]
    have hsub : upperStripE h ⊆ shellE h := by
      intro n hn
      simp only [upperStripE, Finset.mem_filter] at hn
      simp only [shellE, Finset.mem_filter]
      exact ⟨hn.1, by omega, hn.2.2.2⟩
    have hcard : (upperStripE h).card ≤ (shellE h).card := Finset.card_le_card hsub
    have h1a := theorem1_a h hh1
    have h1a_shell : (6 * (B h : ℝ) + 110 : ℝ) ≤ 110 * ((shellE h).card : ℝ) + 641 * (S h : ℝ) := by
      have : 6 * B h + 110 ≤ 110 * (shellE h).card + 641 * S h := by omega
      exact_mod_cast this
    have hden_eq : ((9 * 10 ^ (2 * h - 1) : ℕ) : ℝ) = (9 / 10 : ℝ) * (B h : ℝ) := by
      have hnat : 10 * (9 * 10 ^ (2 * h - 1)) = 9 * B h := by
        rw [B_eq_ten_mul h hh1]; ring
      have hreal : (10 : ℝ) * ((9 * 10 ^ (2 * h - 1) : ℕ) : ℝ) = 9 * (B h : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hB_pos : (0 : ℝ) < (B h : ℝ) := by exact_mod_cast B_pos h
    have hS_pos : (0 : ℝ) < (S h : ℝ) := by exact_mod_cast S_pos h
    have hB_sq : (B h : ℝ) = (S h : ℝ) * (S h : ℝ) := by
      have := B_eq_S_sq h
      rw [sq] at this
      exact_mod_cast this
    have hM_le_S : (M : ℝ) ≤ (S h : ℝ) := by
      have : M ≤ S h := le_trans hMh (nat_le_ten_pow h)
      exact_mod_cast this
    have hdiv_lt : (641 / 99 : ℝ) / ((2 / 33 : ℝ) - b) < (S h : ℝ) :=
      lt_of_lt_of_le hM hM_le_S
    have herr : (641 / 99 : ℝ) < (S h : ℝ) * ((2 / 33 : ℝ) - b) :=
      (div_lt_iff₀ hε).mp hdiv_lt
    have herr_mul : (641 / 99 : ℝ) * (S h : ℝ) < ((2 / 33 : ℝ) - b) * (B h : ℝ) := by
      rw [hB_sq]
      nlinarith
    rw [hden_eq, le_div_iff₀ (by positivity)]
    linarith

end SquarePlusPalindromePositiveShare
