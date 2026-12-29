/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquarePlusPalindromePositiveShare.Section1
public import Mathlib.Tactic.Zify

/-!
# Section 2: Lemma 2.1 (all 3 forms) and Theorem 2(a) (tight, source, liminf)

Pure-kernel proofs of Section 2 of the companion write-up (Lemma 2.1 and
Theorem 2(a)):
* Exact free-digit equidistribution recursion modulo 11 (`equidist_add_free_digit`).
* Lemma 2.1: block form (`lemma2_1_block`), one-digit form (`lemma2_1_one_digit`),
  and fixed-prefix form (`lemma2_1_fixed_prefix`).
* Theorem 2(a): tight proof constant (`theorem2_a_tight`), exact source statement
  constant (`theorem2_a_source`), and `1/40` even-digit shell `liminf` (`theorem2_a_liminf`).

Generated and checked by AI systems.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SquarePlusPalindromePositiveShare

/-! ### Base-10 digit evaluation helpers -/

lemma ofDigits_lt_pow (L : List ℕ) (hL : ∀ d ∈ L, d < 10) :
    Nat.ofDigits 10 L < 10 ^ L.length := by
  induction L with
  | nil => simp
  | cons d rest ih =>
    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ]
    have hd : d < 10 := hL d List.mem_cons_self
    have hr : Nat.ofDigits 10 rest < 10 ^ rest.length :=
      ih (fun x hx => hL x (List.mem_cons_of_mem d hx))
    omega

lemma ofDigits_eq_sum_range (L : List ℕ) :
    Nat.ofDigits 10 L = ∑ k ∈ Finset.range L.length, L.getD k 0 * 10 ^ k := by
  induction L with
  | nil => simp
  | cons d rest ih =>
    rw [Nat.ofDigits_cons, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ, ih]
    rw [Finset.mul_sum]
    have hsum : ∑ k ∈ Finset.range rest.length, rest.getD k 0 * 10 ^ (k + 1) =
        ∑ k ∈ Finset.range rest.length, 10 * (rest.getD k 0 * 10 ^ k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ]; ring
    rw [hsum, add_comm]

/-! ### Palindrome weights modulo 11 and half-list construction -/

/-- Weight of the `i`-th digit pair in a base-10 palindrome of length `2j + 1`. -/
def palWeight (j i : ℕ) : ℕ :=
  if i = j then 10 ^ j else 10 ^ i + 10 ^ (2 * j - i)

lemma ten_pow_mod11 (m : ℕ) : 10 ^ m % 11 = if Even m then 1 else 10 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases hn : Even n
    · have hns : ¬ Even (n + 1) := by
        rcases hn with ⟨k, hk⟩
        intro ⟨k', hk'⟩; omega
      simp [hn, hns]
    · have hns : Even (n + 1) := by
        rw [Nat.not_even_iff_odd] at hn
        rcases hn with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
      simp [hn, hns]

lemma palWeight_mod11_ne_zero (j i : ℕ) (hij : i ≤ j) : palWeight j i % 11 ≠ 0 := by
  rw [palWeight]
  split_ifs with heq
  · rw [ten_pow_mod11]
    split_ifs <;> decide
  · rw [Nat.add_mod, ten_pow_mod11, ten_pow_mod11]
    have hpar : Even (2 * j - i) ↔ Even i := by
      constructor <;> intro ⟨k, hk⟩
      · exact ⟨j - k, by omega⟩
      · exact ⟨j - k, by omega⟩
    by_cases hi : Even i
    · have hi' : Even (2 * j - i) := hpar.mpr hi
      simp [hi, hi']
    · have hi' : ¬ Even (2 * j - i) := fun h => hi (hpar.mp h)
      simp [hi, hi']

/-- Build the `(2j + 1)`-digit palindrome list from its first `j + 1` digits `H`. -/
def palFromHalf (H : List ℕ) : List ℕ :=
  H ++ H.reverse.tail

lemma palFromHalf_length (H : List ℕ) (hH : H ≠ []) :
    (palFromHalf H).length = 2 * H.length - 1 := by
  rw [palFromHalf, List.length_append, List.length_tail, List.length_reverse]
  have hpos : 0 < H.length := List.length_pos_iff.mpr hH
  omega

lemma palFromHalf_palindrome (H : List ℕ) (hH : H ≠ []) :
    (palFromHalf H).Palindrome := by
  have hlen : 0 < H.length := List.length_pos_iff.mpr hH
  have hdrop : H.dropLast ++ [H.getLast hH] = H := List.dropLast_append_getLast hH
  have hrev : H.reverse = H.getLast hH :: H.dropLast.reverse := by
    conv_lhs => rw [← hdrop]
    simp [List.reverse_append]
  rw [List.Palindrome.iff_reverse_eq, palFromHalf, hrev, List.tail_cons]
  conv_lhs => rw [← hdrop]
  conv_rhs => rw [← hdrop]
  simp [List.reverse_append, List.append_assoc]

lemma palFromHalf_getLast (H : List ℕ) (hH : H ≠ []) :
    (palFromHalf H).getLast (by
      rw [palFromHalf]; exact List.append_ne_nil_of_left_ne_nil hH _) = H.head hH := by
  cases H with
  | nil => exact (hH rfl).elim
  | cons a rest =>
    simp only [palFromHalf, List.head_cons]
    cases rest with
    | nil => simp
    | cons b rest' =>
      have hne : (a :: b :: rest').reverse.tail ≠ [] := by
        rw [List.ne_nil_iff_length_pos, List.length_tail, List.length_reverse]
        simp
      rw [List.getLast_append_of_ne_nil (h₂ := hne)]
      have hrev_ne : (a :: b :: rest').reverse ≠ [] := by simp
      have htail_gl : ∀ (L : List ℕ) (h1 : L.tail ≠ []) (h2 : L ≠ []),
          L.tail.getLast h1 = L.getLast h2 := by
        intro L h1 h2
        cases L with
        | nil => exact (h2 rfl).elim
        | cons x xs =>
          simp only [List.tail_cons] at h1 ⊢
          exact (List.getLast_cons h1).symm
      rw [htail_gl _ hne hrev_ne, List.getLast_reverse]
      rfl

lemma palFromHalf_mem_lt (H : List ℕ) (hH : ∀ d ∈ H, d < 10) :
    ∀ d ∈ palFromHalf H, d < 10 := by
  intro d hd
  rw [palFromHalf, List.mem_append] at hd
  rcases hd with hd | hd
  · exact hH d hd
  · exact hH d (List.mem_reverse.mp (List.mem_of_mem_tail hd))

lemma ofDigits_palFromHalf_eq_sum (j : ℕ) (H : List ℕ) (hlen : H.length = j + 1) :
    Nat.ofDigits 10 (palFromHalf H) = ∑ i ∈ Finset.range (j + 1), H.getD i 0 * palWeight j i := by
  have hHne : H ≠ [] := by rw [List.ne_nil_iff_length_pos]; omega
  rw [ofDigits_eq_sum_range, palFromHalf_length H hHne, hlen]
  have hlen2 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  rw [hlen2]
  have hsplit1 : Finset.range (2 * j + 1) =
      Finset.range (j + 1) ∪ Finset.Ico (j + 1) (2 * j + 1) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj1 : Disjoint (Finset.range (j + 1)) (Finset.Ico (j + 1) (2 * j + 1)) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hsplit1, Finset.sum_union hdisj1]
  have hleft : ∑ k ∈ Finset.range (j + 1), (palFromHalf H).getD k 0 * 10 ^ k =
      (∑ i ∈ Finset.range j, H.getD i 0 * 10 ^ i) + H.getD j 0 * 10 ^ j := by
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < H.length := by rw [Finset.mem_range] at hi; omega
      have hget : (palFromHalf H).getD i 0 = H.getD i 0 := by
        rw [palFromHalf, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hi']
      rw [hget]
    · have hj' : j < H.length := by omega
      have hget : (palFromHalf H).getD j 0 = H.getD j 0 := by
        rw [palFromHalf, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hj']
      rw [hget]
  have hright : ∑ k ∈ Finset.Ico (j + 1) (2 * j + 1), (palFromHalf H).getD k 0 * 10 ^ k =
      ∑ i ∈ Finset.range j, H.getD i 0 * 10 ^ (2 * j - i) := by
    symm
    refine Finset.sum_bij (fun i _ => 2 * j - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
    · intro i₁ h₁ i₂ h₂ heq; rw [Finset.mem_range] at h₁ h₂; omega
    · intro k hk; rw [Finset.mem_Ico] at hk
      exact ⟨2 * j - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      rw [Finset.mem_range] at hi
      have hlt : 2 * j - i < (palFromHalf H).length := by
        rw [palFromHalf_length H hHne, hlen]; omega
      have hget : (palFromHalf H).getD (2 * j - i) 0 = H.getD i 0 := by
        have hpal := palFromHalf_palindrome H hHne
        have hrev : (palFromHalf H).reverse = palFromHalf H :=
          List.Palindrome.reverse_eq hpal
        have hi_lt : i < (palFromHalf H).length := by
          rw [palFromHalf_length H hHne, hlen]; omega
        have hi_H : i < H.length := by omega
        have h1 : (palFromHalf H).getD (2 * j - i) 0 = (palFromHalf H)[2 * j - i]'hlt := by
          simp [List.getD_eq_getElem?_getD, hlt]
        have h2 : (palFromHalf H).reverse[i]'(by rw [List.length_reverse]; exact hi_lt) =
            (palFromHalf H)[i]'hi_lt := by simp [hrev]
        rw [List.getElem_reverse] at h2
        have hidx : (palFromHalf H).length - 1 - i = 2 * j - i := by
          rw [palFromHalf_length H hHne, hlen]; omega
        have h3 : (palFromHalf H)[2 * j - i]'hlt = (palFromHalf H)[i]'hi_lt := by
          convert h2 using 2
          exact hidx.symm
        have h4 : (palFromHalf H)[i]'hi_lt = H[i]'hi_H := by
          simp [palFromHalf, List.getElem_append_left hi_H]
        have h5 : H.getD i 0 = H[i]'hi_H := by
          simp [List.getD_eq_getElem?_getD, hi_H]
        rw [h1, h3, h4, ← h5]
      rw [hget]
  rw [hleft, hright, Finset.sum_range_succ]
  have hcomb : (∑ i ∈ Finset.range j, H.getD i 0 * 10 ^ i) + H.getD j 0 * 10 ^ j +
      (∑ i ∈ Finset.range j, H.getD i 0 * 10 ^ (2 * j - i)) =
      (∑ i ∈ Finset.range j, H.getD i 0 * (10 ^ i + 10 ^ (2 * j - i))) + H.getD j 0 * 10 ^ j := by
    have : (∑ i ∈ Finset.range j, H.getD i 0 * 10 ^ i) +
        (∑ i ∈ Finset.range j, H.getD i 0 * 10 ^ (2 * j - i)) =
        ∑ i ∈ Finset.range j, H.getD i 0 * (10 ^ i + 10 ^ (2 * j - i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    omega
  rw [hcomb]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp [palWeight, Nat.ne_of_lt hi]
  · simp [palWeight]

lemma digits_ofDigits_palFromHalf (H : List ℕ) (hH : H ≠ [])
    (h1 : 1 ≤ H.head hH) (h9 : ∀ d ∈ H, d < 10) :
    Nat.digits 10 (Nat.ofDigits 10 (palFromHalf H)) = palFromHalf H := by
  apply Nat.digits_ofDigits 10 (by decide) (palFromHalf H) (palFromHalf_mem_lt H h9)
  intro hnil
  rw [palFromHalf_getLast H hH]
  omega

lemma palFromHalf_take_eq (j P : ℕ) (hlo : 10 ^ (2 * j) ≤ P) (hhi : P < 10 ^ (2 * j + 1))
    (hpal : IsPal P) :
    palFromHalf ((Nat.digits 10 P).take (j + 1)) = Nat.digits 10 P := by
  have hlen : (Nat.digits 10 P).length = 2 * j + 1 := by
    have h1 : (Nat.digits 10 P).length ≤ 2 * j + 1 :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) P).mpr hhi
    have h2 : 2 * j < (Nat.digits 10 P).length :=
      (Nat.lt_digits_length_iff (by decide : 1 < 10) P).mpr hlo
    omega
  have hHlen : ((Nat.digits 10 P).take (j + 1)).length = j + 1 := by
    rw [List.length_take, hlen]; omega
  have hHne : (Nat.digits 10 P).take (j + 1) ≠ [] := by
    rw [List.ne_nil_iff_length_pos, hHlen]; omega
  have hDrev : (Nat.digits 10 P).reverse = Nat.digits 10 P :=
    List.Palindrome.reverse_eq hpal
  apply List.ext_getElem
  · rw [palFromHalf_length _ hHne, hHlen, hlen]; omega
  · intro i hi1 hi2
    by_cases hij : i < j + 1
    · have hij' : i < ((Nat.digits 10 P).take (j + 1)).length := by omega
      simp only [palFromHalf, List.getElem_append_left hij', List.getElem_take]
    · have hij' : ((Nat.digits 10 P).take (j + 1)).length ≤ i := by omega
      simp only [palFromHalf, List.getElem_append_right hij']
      rw [List.getElem_tail, List.getElem_reverse, List.getElem_take]
      have hrev_i : (Nat.digits 10 P).reverse[i]'(by rw [List.length_reverse]; exact hi2) =
          (Nat.digits 10 P)[i]'hi2 := by simp [hDrev]
      rw [List.getElem_reverse] at hrev_i
      convert hrev_i using 2
      rw [hHlen, hlen]
      omega

/-! ### Free-digit equidistribution engine modulo 11 -/

lemma filter_add_mul_mod11_card (a b r : ℕ) (hb : b % 11 ≠ 0) (hr : r < 11) :
    ((Finset.range 10).filter (fun d => (a + d * b) % 11 = r)).card =
      if a % 11 = (r + b) % 11 then 0 else 1 := by
  have htab : ∀ x < 11, ∀ y < 11, y ≠ 0 → ∀ z < 11,
      ((Finset.range 10).filter (fun d => (x + d * y) % 11 = z)).card =
        if x = (z + y) % 11 then 0 else 1 := by decide
  have h1 := htab (a % 11) (Nat.mod_lt a (by decide))
    (b % 11) (Nat.mod_lt b (by decide)) hb r hr
  have hmod1 : (r + b % 11) % 11 = (r + b) % 11 := by omega
  rw [hmod1] at h1
  convert h1 using 2
  ext d
  simp only [Finset.mem_filter, Finset.mem_range]
  have hdb : (d * b) % 11 = (d * (b % 11)) % 11 := by
    rw [Nat.mul_mod d b 11, Nat.mul_mod d (b % 11) 11, Nat.mod_mod]
  have hmod2 : (a + d * b) % 11 = (a % 11 + d * (b % 11)) % 11 := by omega
  rw [hmod2]

/-- Adding one free base-10 digit `d ∈ {0, ..., 9}` with weight `w` (`w % 11 ≠ 0`)
preserves the uniform residue-class deviation bound `|11 * c_r - |S|| ≤ K`. -/
lemma equidist_add_free_digit {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℕ) (w : ℕ) (K : ℤ)
    (hw : w % 11 ≠ 0)
    (hS : ∀ r < 11, |11 * ((S.filter (fun x => f x % 11 = r)).card : ℤ) - (S.card : ℤ)| ≤ K) :
    ∀ r < 11,
      |11 * (((S ×ˢ Finset.range 10).filter (fun p => (f p.1 + p.2 * w) % 11 = r)).card : ℤ) -
        ((S ×ˢ Finset.range 10).card : ℤ)| ≤ K := by
  intro r hr
  have hcard_prod : (S ×ˢ Finset.range 10).card = S.card * 10 := by
    rw [Finset.card_product, Finset.card_range]
  have hcount : ((S ×ˢ Finset.range 10).filter (fun p => (f p.1 + p.2 * w) % 11 = r)).card =
      S.card - (S.filter (fun x => f x % 11 = (r + w) % 11)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    have hinner : ∀ x ∈ S,
        ∑ d ∈ Finset.range 10, (if (f x + d * w) % 11 = r then 1 else 0) =
          if f x % 11 = (r + w) % 11 then 0 else 1 := by
      intro x _
      rw [← Finset.card_filter]
      exact filter_add_mul_mod11_card (f x) w r hw hr
    rw [Finset.sum_congr rfl hinner]
    have hcomp : ∑ x ∈ S, (if f x % 11 = (r + w) % 11 then 0 else 1) +
        ∑ x ∈ S, (if f x % 11 = (r + w) % 11 then 1 else 0) = S.card := by
      rw [← Finset.sum_add_distrib]
      have : ∀ x ∈ S, (if f x % 11 = (r + w) % 11 then 0 else 1) +
          (if f x % 11 = (r + w) % 11 then 1 else 0) = 1 := by
        intro x _; split_ifs <;> rfl
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
    rw [← Finset.card_filter] at hcomp
    omega
  have hle : (S.filter (fun x => f x % 11 = (r + w) % 11)).card ≤ S.card :=
    Finset.card_filter_le _ _
  have hcast : (((S ×ˢ Finset.range 10).filter (fun p => (f p.1 + p.2 * w) % 11 = r)).card : ℤ) =
      (S.card : ℤ) - ((S.filter (fun x => f x % 11 = (r + w) % 11)).card : ℤ) := by
    rw [hcount]
    omega
  rw [hcast, hcard_prod]
  have halg : 11 * ((S.card : ℤ) - ((S.filter (fun x => f x % 11 = (r + w) % 11)).card : ℤ)) -
      ((S.card * 10 : ℕ) : ℤ) =
      -(11 * ((S.filter (fun x => f x % 11 = (r + w) % 11)).card : ℤ) - (S.card : ℤ)) := by
    push_cast; ring
  rw [halg, abs_neg]
  exact hS ((r + w) % 11) (Nat.mod_lt _ (by decide))

/-- All lists of length `k` with entries in `{0, ..., 9}`. -/
def digitTuples : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k + 1 => (digitTuples k ×ˢ Finset.range 10).image (fun p => p.2 :: p.1)

lemma mem_digitTuples (k : ℕ) (L : List ℕ) :
    L ∈ digitTuples k ↔ L.length = k ∧ ∀ d ∈ L, d < 10 := by
  induction k generalizing L with
  | zero =>
    simp only [digitTuples, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, by simp⟩
    · rintro ⟨rfl, _⟩; rfl
  | succ n ih =>
    simp only [digitTuples, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨rest, d, ⟨hrest, hd⟩, rfl⟩
      rw [ih] at hrest
      refine ⟨by simp [hrest.1], ?_⟩
      intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hd
      · exact hrest.2 x hx
    · rintro ⟨hlen, hlt⟩
      cases L with
      | nil => simp at hlen
      | cons d rest =>
        refine ⟨rest, d, ⟨(ih rest).mpr ⟨by simp at hlen; omega,
          fun x hx => hlt x (List.mem_cons_of_mem d hx)⟩, hlt d List.mem_cons_self⟩, rfl⟩

lemma card_digitTuples (k : ℕ) : (digitTuples k).card = 10 ^ k := by
  induction k with
  | zero => simp [digitTuples]
  | succ n ih =>
    rw [digitTuples, Finset.card_image_of_injective]
    · rw [Finset.card_product, ih, Finset.card_range, pow_succ]
    · intro p₁ p₂ h
      simp only [List.cons.injEq] at h
      exact Prod.ext h.2 h.1

/-- Weighted dot product `∑ w_i * d_i` of two lists. -/
def weightedSum : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | w :: ws, d :: ds => d * w + weightedSum ws ds

lemma weightedSum_eq_sum (ws ds : List ℕ) (hlen : ws.length = ds.length) :
    weightedSum ws ds = ∑ i ∈ Finset.range ws.length, ds.getD i 0 * ws.getD i 0 := by
  induction ws generalizing ds with
  | nil => simp [weightedSum]
  | cons w ws' ih =>
    cases ds with
    | nil => simp at hlen
    | cons d ds' =>
      simp only [weightedSum, List.length_cons] at hlen ⊢
      rw [Finset.sum_range_succ', ih ds' (by omega)]
      simp [add_comm]

/-- Iterated equidistribution over any list of free digits with weights nonzero mod 11. -/
lemma equidist_add_weights {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℕ) (ws : List ℕ) (K : ℤ)
    (hws : ∀ w ∈ ws, w % 11 ≠ 0)
    (hS : ∀ r < 11, |11 * ((S.filter (fun x => f x % 11 = r)).card : ℤ) - (S.card : ℤ)| ≤ K) :
    ∀ r < 11,
      |11 * (((S ×ˢ digitTuples ws.length).filter
          (fun p => (f p.1 + weightedSum ws p.2) % 11 = r)).card : ℤ) -
        ((S ×ˢ digitTuples ws.length).card : ℤ)| ≤ K := by
  induction ws with
  | nil =>
    intro r hr
    have hcard_eq : (S ×ˢ digitTuples 0).card = S.card := by
      rw [Finset.card_product, card_digitTuples, pow_zero, mul_one]
    have hfilt_eq : ((S ×ˢ digitTuples 0).filter
        (fun p => (f p.1 + weightedSum [] p.2) % 11 = r)).card =
        (S.filter (fun x => f x % 11 = r)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        rw [Finset.mem_filter]
        exact ⟨hp.1.1, by simpa [weightedSum] using hp.2⟩
      · intro p₁ h₁ p₂ h₂ heq
        rw [Finset.mem_filter, Finset.mem_product, digitTuples, Finset.mem_singleton] at h₁ h₂
        exact Prod.ext heq (h₁.1.2.trans h₂.1.2.symm)
      · intro x hx
        rw [Finset.mem_filter] at hx
        refine ⟨(x, []), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_product, digitTuples, Finset.mem_singleton]
        exact ⟨⟨hx.1, rfl⟩, by simpa [weightedSum] using hx.2⟩
    rw [List.length_nil, hcard_eq, hfilt_eq]
    exact hS r hr
  | cons w ws' ih =>
    intro r hr
    have hw : w % 11 ≠ 0 := hws w List.mem_cons_self
    have hws' : ∀ w' ∈ ws', w' % 11 ≠ 0 := fun w' hw' => hws w' (List.mem_cons_of_mem w hw')
    have hprev := ih hws'
    have hstep := equidist_add_free_digit (S ×ˢ digitTuples ws'.length)
      (fun p => f p.1 + weightedSum ws' p.2) w K hw hprev r hr
    have hcard_eq : (S ×ˢ digitTuples (w :: ws').length).card =
        ((S ×ˢ digitTuples ws'.length) ×ˢ Finset.range 10).card := by
      simp only [Finset.card_product, card_digitTuples, List.length_cons, Finset.card_range, pow_succ]
      ring
    have hfilt_eq : ((S ×ˢ digitTuples (w :: ws').length).filter
        (fun p => (f p.1 + weightedSum (w :: ws') p.2) % 11 = r)).card =
        (((S ×ˢ digitTuples ws'.length) ×ˢ Finset.range 10).filter
          (fun q => (f q.1.1 + weightedSum ws' q.1.2 + q.2 * w) % 11 = r)).card := by
      symm
      refine Finset.card_bij (fun q _ => (q.1.1, q.2 :: q.1.2)) ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at hq
        rw [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hq.1.1.1, ?_⟩, ?_⟩
        · rw [List.length_cons, digitTuples, Finset.mem_image]
          exact ⟨(q.1.2, q.2), Finset.mem_product.mpr ⟨hq.1.1.2, hq.1.2⟩, rfl⟩
        · simp only [weightedSum]
          have : f q.1.1 + (q.2 * w + weightedSum ws' q.1.2) =
              f q.1.1 + weightedSum ws' q.1.2 + q.2 * w := by ring
          rw [this]
          exact hq.2
      · intro q₁ _ q₂ _ heq
        simp only [Prod.mk.injEq, List.cons.injEq] at heq
        exact Prod.ext (Prod.ext heq.1 heq.2.2) heq.2.1
      · intro p hp
        rcases p with ⟨x, L⟩
        rw [Finset.mem_filter, Finset.mem_product, List.length_cons, mem_digitTuples] at hp
        cases L with
        | nil => simp at hp
        | cons d ds =>
          have hds_len : ds.length = ws'.length := by
            have h1 := hp.1.2.1
            simp only [List.length_cons] at h1
            omega
          refine ⟨((x, ds), d), ?_, rfl⟩
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_range]
          refine ⟨⟨⟨hp.1.1, (mem_digitTuples _ _).mpr ⟨hds_len,
            fun y hy => hp.1.2.2 y (List.mem_cons_of_mem d hy)⟩⟩,
            hp.1.2.2 d List.mem_cons_self⟩, ?_⟩
          have h2 := hp.2
          simp only [weightedSum] at h2
          have : f x + weightedSum ws' ds + d * w = f x + (d * w + weightedSum ws' ds) := by ring
          rw [this]
          exact h2
    rw [hcard_eq, hfilt_eq]
    exact hstep

/-! ### Lemma 2.1 (block, one-digit, and fixed-prefix forms) -/

/-- **Lemma 2.1 (block form)**: for `j ≥ 1` and nonempty `A ⊆ {1, ..., 9}`,
`|Π| = |A| · 10^j` and `|11 · #{P ∈ Π : P ≡ r (mod 11)} - |Π|| ≤ 11` for every `r < 11`. -/
theorem lemma2_1_block (j : ℕ) (A : Finset ℕ) (hj : 1 ≤ j)
    (hA_ne : A.Nonempty) (hA_sub : A ⊆ Finset.Icc 1 9) :
    (oddLeadPals j A).card = A.card * 10 ^ j ∧
      ∀ r : ℕ, r < 11 →
        |11 * (((oddLeadPals j A).filter (fun P => P % 11 = r)).card : ℤ) -
          ((oddLeadPals j A).card : ℤ)| ≤ 11 := by
  classical
  let ws : List ℕ := List.ofFn (fun i : Fin j => palWeight j (i.1 + 1))
  have hws_len : ws.length = j := List.length_ofFn
  have hws_nz : ∀ w ∈ ws, w % 11 ≠ 0 := by
    intro w hw
    rw [List.mem_ofFn] at hw
    rcases hw with ⟨i, rfl⟩
    exact palWeight_mod11_ne_zero j (i.1 + 1) (by omega)
  let baseF (a : ℕ) : ℕ := a * palWeight j 0
  have hpal0_mod : palWeight j 0 % 11 = 2 := by
    have hpw : palWeight j 0 = 10 ^ 0 + 10 ^ (2 * j - 0) := by
      simp only [palWeight, ite_eq_right_iff]; intro heq; omega
    rw [hpw, Nat.add_mod, pow_zero, ten_pow_mod11]
    simp
  have hbase_inj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, baseF a₁ % 11 = baseF a₂ % 11 → a₁ = a₂ := by
    intro a₁ h₁ a₂ h₂ heq
    have ha₁ := Finset.mem_Icc.mp (hA_sub h₁)
    have ha₂ := Finset.mem_Icc.mp (hA_sub h₂)
    dsimp only [baseF] at heq
    rw [Nat.mul_mod, Nat.mul_mod a₂, hpal0_mod] at heq
    omega
  have hA_card_le : A.card ≤ 9 := by
    calc A.card ≤ (Finset.Icc 1 9).card := Finset.card_le_card hA_sub
      _ = 9 := by decide
  have hbase_equidist : ∀ r < 11,
      |11 * ((A.filter (fun a => baseF a % 11 = r)).card : ℤ) - (A.card : ℤ)| ≤ 11 := by
    intro r _
    have hle1 : (A.filter (fun a => baseF a % 11 = r)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a₁ h₁ a₂ h₂
      rw [Finset.mem_filter] at h₁ h₂
      exact hbase_inj a₁ h₁.1 a₂ h₂.1 (h₁.2.trans h₂.2.symm)
    have hA_pos : 1 ≤ A.card := Finset.Nonempty.card_pos hA_ne
    have hcases : (A.filter (fun a => baseF a % 11 = r)).card = 0 ∨
        (A.filter (fun a => baseF a % 11 = r)).card = 1 := by omega
    rcases hcases with h0 | h1
    · rw [h0, Nat.cast_zero, mul_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      omega
    · rw [h1, Nat.cast_one, mul_one, abs_of_nonneg (by omega)]
      omega
  -- Bijection `(a, L) ∈ A ×ˢ digitTuples j ↔ P ∈ oddLeadPals j A`
  let mkP (p : ℕ × List ℕ) : ℕ := Nat.ofDigits 10 (palFromHalf (p.1 :: p.2))
  have hmkP_eq : ∀ p ∈ A ×ˢ digitTuples j,
      mkP p = baseF p.1 + weightedSum ws p.2 := by
    intro p hp
    rw [Finset.mem_product, mem_digitTuples] at hp
    have hlen : (p.1 :: p.2).length = j + 1 := by simp [hp.2.1]
    dsimp only [mkP]
    rw [ofDigits_palFromHalf_eq_sum j (p.1 :: p.2) hlen, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, baseF]
    rw [add_comm]
    congr 1
    rw [weightedSum_eq_sum ws p.2 (by rw [hws_len, hp.2.1]), hws_len]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hws_i : ws.getD i 0 = palWeight j (i + 1) := by
      simp [ws, List.getD_eq_getElem?_getD, hi]
    rw [hws_i]
  have hmkP_mem : ∀ p ∈ A ×ˢ digitTuples j, mkP p ∈ oddLeadPals j A := by
    intro p hp
    rw [Finset.mem_product, mem_digitTuples] at hp
    have ha := Finset.mem_Icc.mp (hA_sub hp.1)
    have hH9 : ∀ d ∈ p.1 :: p.2, d < 10 := by
      intro d hd; rw [List.mem_cons] at hd
      rcases hd with rfl | hd
      · omega
      · exact hp.2.2 d hd
    have hdig : Nat.digits 10 (mkP p) = palFromHalf (p.1 :: p.2) :=
      digits_ofDigits_palFromHalf (p.1 :: p.2) (List.cons_ne_nil _ _) (by simp; omega) hH9
    have hlen : (Nat.digits 10 (mkP p)).length = 2 * j + 1 := by
      rw [hdig, palFromHalf_length _ (List.cons_ne_nil _ _), List.length_cons, hp.2.1]; omega
    have hlo : 10 ^ (2 * j) ≤ mkP p :=
      (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mp (by omega)
    have hhi : mkP p < 10 ^ (2 * j + 1) :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) _).mp (by omega)
    have hpal : IsPal (mkP p) := by
      rw [IsPal, hdig]; exact palFromHalf_palindrome _ (List.cons_ne_nil _ _)
    have hmod10 : mkP p % 10 = p.1 := by
      dsimp only [mkP]
      rw [palFromHalf, List.cons_append, Nat.ofDigits_cons]
      omega
    simp only [oddLeadPals, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hlo, hhi⟩, hpal, hmod10.symm ▸ hp.1⟩
  have hmkP_inj : ∀ p₁ ∈ A ×ˢ digitTuples j, ∀ p₂ ∈ A ×ˢ digitTuples j,
      mkP p₁ = mkP p₂ → p₁ = p₂ := by
    intro p₁ h₁ p₂ h₂ heq
    rw [Finset.mem_product, mem_digitTuples] at h₁ h₂
    have ha₁ := Finset.mem_Icc.mp (hA_sub h₁.1)
    have ha₂ := Finset.mem_Icc.mp (hA_sub h₂.1)
    have hd₁ : Nat.digits 10 (mkP p₁) = palFromHalf (p₁.1 :: p₁.2) :=
      digits_ofDigits_palFromHalf (p₁.1 :: p₁.2) (List.cons_ne_nil _ _) (by simp; omega)
        (fun d hd => by rw [List.mem_cons] at hd; rcases hd with rfl | hd <;> [omega; exact h₁.2.2 d hd])
    have hd₂ : Nat.digits 10 (mkP p₂) = palFromHalf (p₂.1 :: p₂.2) :=
      digits_ofDigits_palFromHalf (p₂.1 :: p₂.2) (List.cons_ne_nil _ _) (by simp; omega)
        (fun d hd => by rw [List.mem_cons] at hd; rcases hd with rfl | hd <;> [omega; exact h₂.2.2 d hd])
    have hpal_eq : palFromHalf (p₁.1 :: p₁.2) = palFromHalf (p₂.1 :: p₂.2) := by
      rw [← hd₁, ← hd₂, heq]
    have htake : (palFromHalf (p₁.1 :: p₁.2)).take (j + 1) =
        (palFromHalf (p₂.1 :: p₂.2)).take (j + 1) := congrArg (List.take (j + 1)) hpal_eq
    have ht1 : (palFromHalf (p₁.1 :: p₁.2)).take (j + 1) = p₁.1 :: p₁.2 := by
      rw [palFromHalf, List.take_left' (by simp [h₁.2.1])]
    have ht2 : (palFromHalf (p₂.1 :: p₂.2)).take (j + 1) = p₂.1 :: p₂.2 := by
      rw [palFromHalf, List.take_left' (by simp [h₂.2.1])]
    rw [ht1, ht2, List.cons.injEq] at htake
    exact Prod.ext htake.1 htake.2
  have hmkP_surj : ∀ P ∈ oddLeadPals j A, ∃ p ∈ A ×ˢ digitTuples j, mkP p = P := by
    intro P hP
    simp only [oddLeadPals, Finset.mem_filter, Finset.mem_Ico] at hP
    rcases hP with ⟨⟨hlo, hhi⟩, hpal, hmod⟩
    have hlen : (Nat.digits 10 P).length = 2 * j + 1 := by
      have h1 := (Nat.digits_length_le_iff (by decide : 1 < 10) P).mpr hhi
      have h2 := (Nat.lt_digits_length_iff (by decide : 1 < 10) P).mpr hlo
      omega
    have hH_eq := palFromHalf_take_eq j P hlo hhi hpal
    let H := (Nat.digits 10 P).take (j + 1)
    have hHlen : H.length = j + 1 := by dsimp only [H]; rw [List.length_take, hlen]; omega
    cases hHc : H with
    | nil => simp [hHc] at hHlen
    | cons a rest =>
      have hP_pos : P ≠ 0 := by
        have : 0 < 10 ^ (2 * j) := by positivity
        omega
      have ha_eq : a = P % 10 := by
        have hhd : H[0]'(by omega) = (Nat.digits 10 P)[0]'(by omega) := by
          dsimp only [H]; rw [List.getElem_take]
        have h0 : (Nat.digits 10 P)[0]'(by omega) = P % 10 := by
          have := Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < P)
          simp [this]
        simpa [hHc] using hhd.trans h0
      refine ⟨(a, rest), ?_, ?_⟩
      · rw [Finset.mem_product, mem_digitTuples]
        refine ⟨ha_eq ▸ hmod, by simp [hHc] at hHlen; omega, ?_⟩
        intro d hd
        have hdH : d ∈ H := by rw [hHc]; exact List.mem_cons_of_mem a hd
        exact Nat.digits_lt_base (by decide) (List.mem_of_mem_take hdH)
      · dsimp only [mkP]
        rw [← hHc, hH_eq, Nat.ofDigits_digits]
  have hcard_bij : (oddLeadPals j A).card = (A ×ˢ digitTuples j).card := by
    symm
    exact Finset.card_bij (fun p _ => mkP p) hmkP_mem hmkP_inj
      (fun P hP => let ⟨p, hp, hEq⟩ := hmkP_surj P hP; ⟨p, hp, hEq⟩)
  refine ⟨by rw [hcard_bij, Finset.card_product, card_digitTuples], ?_⟩
  intro r hr
  have hfilt_bij : ((oddLeadPals j A).filter (fun P => P % 11 = r)).card =
      ((A ×ˢ digitTuples ws.length).filter
        (fun p => (baseF p.1 + weightedSum ws p.2) % 11 = r)).card := by
    rw [hws_len]
    symm
    refine Finset.card_bij (fun p _ => mkP p) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hmkP_mem p hp.1, (hmkP_eq p hp.1).symm ▸ hp.2⟩
    · intro p₁ h₁ p₂ h₂ heq
      exact hmkP_inj p₁ (Finset.mem_filter.mp h₁).1 p₂ (Finset.mem_filter.mp h₂).1 heq
    · intro P hP
      rw [Finset.mem_filter] at hP
      obtain ⟨p, hp, rfl⟩ := hmkP_surj P hP.1
      refine ⟨p, Finset.mem_filter.mpr ⟨hp, ?_⟩, rfl⟩
      rw [← hmkP_eq p hp]
      exact hP.2
  rw [hfilt_bij, hcard_bij, ← hws_len]
  exact equidist_add_weights A baseF ws 11 hws_nz hbase_equidist r hr

/-- **Lemma 2.1 (one-digit form)**: both `{0, ..., 9}` and `{1, ..., 9}` have residue-class
deviations modulo 11 at most `1` (`|11 · c - |Π|| ≤ 11`). -/
theorem lemma2_1_one_digit (r : ℕ) (hr : r < 11) :
    |11 * (((Finset.range 10).filter (fun P => P % 11 = r)).card : ℤ) - 10| ≤ 11 ∧
    |11 * (((Finset.Icc 1 9).filter (fun P => P % 11 = r)).card : ℤ) - 9| ≤ 11 := by
  have htab : ∀ x < 11,
      |11 * (((Finset.range 10).filter (fun P => P % 11 = x)).card : ℤ) - 10| ≤ 11 ∧
      |11 * (((Finset.Icc 1 9).filter (fun P => P % 11 = x)).card : ℤ) - 9| ≤ 11 := by decide
  exact htab r hr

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
  classical
  let m := j + 1 - t
  let ws : List ℕ := List.ofFn (fun i : Fin m => palWeight j (t + i.1))
  have hws_len : ws.length = m := List.length_ofFn
  have hws_nz : ∀ w ∈ ws, w % 11 ≠ 0 := by
    intro w hw
    rw [List.mem_ofFn] at hw
    rcases hw with ⟨i, rfl⟩
    exact palWeight_mod11_ne_zero j (t + i.1) (by omega)
  let baseVal : ℕ := ∑ i ∈ Finset.range t, (List.ofFn pref).getD i 0 * palWeight j i
  let S₀ : Finset Unit := {()}
  have hS₀_equidist : ∀ r < 11,
      |11 * ((S₀.filter (fun _ => baseVal % 11 = r)).card : ℤ) - (S₀.card : ℤ)| ≤ 10 := by
    intro r _
    by_cases heq : baseVal % 11 = r
    · simp [S₀, heq]
    · simp [S₀, heq]
  let mkP (p : Unit × List ℕ) : ℕ := Nat.ofDigits 10 (palFromHalf (List.ofFn pref ++ p.2))
  have hmkP_eq : ∀ p ∈ S₀ ×ˢ digitTuples m,
      mkP p = baseVal + weightedSum ws p.2 := by
    intro p hp
    rw [Finset.mem_product, mem_digitTuples] at hp
    have hlen : (List.ofFn pref ++ p.2).length = j + 1 := by
      rw [List.length_append, List.length_ofFn, hp.2.1]; omega
    dsimp only [mkP]
    rw [ofDigits_palFromHalf_eq_sum j (List.ofFn pref ++ p.2) hlen]
    have hsplit : Finset.range (j + 1) = Finset.range t ∪ Finset.Ico t (j + 1) := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range t) (Finset.Ico t (j + 1)) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hget : (List.ofFn pref ++ p.2).getD i 0 = (List.ofFn pref).getD i 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [List.length_ofFn]; exact hi)]
      rw [hget]
    · rw [weightedSum_eq_sum ws p.2 (by rw [hws_len, hp.2.1]), hws_len]
      symm
      refine Finset.sum_bij (fun i _ => t + i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
      · intro i₁ _ i₂ _ heq; omega
      · intro k hk; rw [Finset.mem_Ico] at hk
        exact ⟨k - t, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi
        rw [Finset.mem_range] at hi
        have hget : (List.ofFn pref ++ p.2).getD (t + i) 0 = p.2.getD i 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by rw [List.length_ofFn]; omega), List.length_ofFn]
          have : t + i - t = i := by omega
          rw [this]
        have hws_i : ws.getD i 0 = palWeight j (t + i) := by
          simp [ws, List.getD_eq_getElem?_getD, hi]
        rw [hget, hws_i]
  have hpref_ne : List.ofFn pref ≠ [] := by
    rw [List.ne_nil_iff_length_pos, List.length_ofFn]; omega
  have hmkP_mem : ∀ p ∈ S₀ ×ˢ digitTuples m, mkP p ∈ fixedPrefixPals j t pref := by
    intro p hp
    rw [Finset.mem_product, mem_digitTuples] at hp
    have hHne : List.ofFn pref ++ p.2 ≠ [] := List.append_ne_nil_of_left_ne_nil hpref_ne _
    have hH1 : 1 ≤ (List.ofFn pref ++ p.2).head hHne := by
      have hhd : (List.ofFn pref ++ p.2).head hHne = pref ⟨0, by omega⟩ := by
        rw [List.head_append_of_ne_nil hpref_ne, List.head_eq_getElem_zero, List.getElem_ofFn]
      rw [hhd]
      exact (h0 (by omega)).1
    have hH9 : ∀ d ∈ List.ofFn pref ++ p.2, d < 10 := by
      intro d hdm
      rw [List.mem_append] at hdm
      rcases hdm with hdm | hdm
      · rw [List.mem_ofFn] at hdm
        rcases hdm with ⟨i, rfl⟩
        have := hd i; omega
      · exact hp.2.2 d hdm
    have hdig : Nat.digits 10 (mkP p) = palFromHalf (List.ofFn pref ++ p.2) :=
      digits_ofDigits_palFromHalf _ hHne hH1 hH9
    have hlen : (Nat.digits 10 (mkP p)).length = 2 * j + 1 := by
      rw [hdig, palFromHalf_length _ hHne, List.length_append, List.length_ofFn, hp.2.1]; omega
    have hlo : 10 ^ (2 * j) ≤ mkP p :=
      (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mp (by omega)
    have hhi : mkP p < 10 ^ (2 * j + 1) :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) _).mp (by omega)
    have hpal : IsPal (mkP p) := by
      rw [IsPal, hdig]; exact palFromHalf_palindrome _ hHne
    simp only [fixedPrefixPals, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hlo, hhi⟩, hpal, ?_⟩
    intro i
    rw [hdig, palFromHalf, List.getElem?_append_left (by rw [List.length_append, List.length_ofFn]; omega),
      List.getElem?_append_left (by rw [List.length_ofFn]; exact i.2)]
    simp [i.2]
  have hmkP_inj : ∀ p₁ ∈ S₀ ×ˢ digitTuples m, ∀ p₂ ∈ S₀ ×ˢ digitTuples m,
      mkP p₁ = mkP p₂ → p₁ = p₂ := by
    intro p₁ h₁ p₂ h₂ heq
    rw [Finset.mem_product, mem_digitTuples] at h₁ h₂
    have hHne₁ : List.ofFn pref ++ p₁.2 ≠ [] := List.append_ne_nil_of_left_ne_nil hpref_ne _
    have hHne₂ : List.ofFn pref ++ p₂.2 ≠ [] := List.append_ne_nil_of_left_ne_nil hpref_ne _
    have hhd : ∀ L, (List.ofFn pref ++ L).head (List.append_ne_nil_of_left_ne_nil hpref_ne _) =
        pref ⟨0, by omega⟩ := fun L => by
      rw [List.head_append_of_ne_nil hpref_ne, List.head_eq_getElem_zero, List.getElem_ofFn]
    have hd₁ : Nat.digits 10 (mkP p₁) = palFromHalf (List.ofFn pref ++ p₁.2) :=
      digits_ofDigits_palFromHalf (List.ofFn pref ++ p₁.2) hHne₁
        (by rw [hhd]; exact (h0 (by omega)).1)
        (fun d hdm => by
          rw [List.mem_append] at hdm
          rcases hdm with hdm | hdm
          · rw [List.mem_ofFn] at hdm; rcases hdm with ⟨i, rfl⟩; have := hd i; omega
          · exact h₁.2.2 d hdm)
    have hd₂ : Nat.digits 10 (mkP p₂) = palFromHalf (List.ofFn pref ++ p₂.2) :=
      digits_ofDigits_palFromHalf (List.ofFn pref ++ p₂.2) hHne₂
        (by rw [hhd]; exact (h0 (by omega)).1)
        (fun d hdm => by
          rw [List.mem_append] at hdm
          rcases hdm with hdm | hdm
          · rw [List.mem_ofFn] at hdm; rcases hdm with ⟨i, rfl⟩; have := hd i; omega
          · exact h₂.2.2 d hdm)
    have hpal_eq : palFromHalf (List.ofFn pref ++ p₁.2) = palFromHalf (List.ofFn pref ++ p₂.2) := by
      rw [← hd₁, ← hd₂, heq]
    have htake := congrArg (List.take (j + 1)) hpal_eq
    have ht1 : (palFromHalf (List.ofFn pref ++ p₁.2)).take (j + 1) = List.ofFn pref ++ p₁.2 := by
      rw [palFromHalf, List.take_left' (by rw [List.length_append, List.length_ofFn, h₁.2.1]; omega)]
    have ht2 : (palFromHalf (List.ofFn pref ++ p₂.2)).take (j + 1) = List.ofFn pref ++ p₂.2 := by
      rw [palFromHalf, List.take_left' (by rw [List.length_append, List.length_ofFn, h₂.2.1]; omega)]
    rw [ht1, ht2, List.append_right_inj] at htake
    exact Prod.ext (Subsingleton.elim _ _) htake
  have hmkP_surj : ∀ P ∈ fixedPrefixPals j t pref, ∃ p ∈ S₀ ×ˢ digitTuples m, mkP p = P := by
    intro P hP
    simp only [fixedPrefixPals, Finset.mem_filter, Finset.mem_Ico] at hP
    rcases hP with ⟨⟨hlo, hhi⟩, hpal, hprefP⟩
    have hlen : (Nat.digits 10 P).length = 2 * j + 1 := by
      have h1 := (Nat.digits_length_le_iff (by decide : 1 < 10) P).mpr hhi
      have h2 := (Nat.lt_digits_length_iff (by decide : 1 < 10) P).mpr hlo
      omega
    have hH_eq := palFromHalf_take_eq j P hlo hhi hpal
    let H := (Nat.digits 10 P).take (j + 1)
    have hHlen : H.length = j + 1 := by dsimp only [H]; rw [List.length_take, hlen]; omega
    have hH_split : List.ofFn pref ++ H.drop t = H := by
      have htake_t : H.take t = List.ofFn pref := by
        apply List.ext_getElem
        · rw [List.length_take, hHlen, List.length_ofFn]; omega
        · intro i hi1 hi2
          rw [List.length_ofFn] at hi2
          have hgi := hprefP ⟨i, hi2⟩
          have hltD : i < (Nat.digits 10 P).length := by omega
          rw [List.getElem?_eq_getElem hltD, Option.some.injEq] at hgi
          simp [H, List.getElem_take, List.getElem_ofFn, hgi]
      rw [← htake_t, List.take_append_drop]
    refine ⟨((), H.drop t), ?_, ?_⟩
    · rw [Finset.mem_product, mem_digitTuples]
      refine ⟨Finset.mem_singleton_self (), by rw [List.length_drop, hHlen], ?_⟩
      intro d hdm
      exact Nat.digits_lt_base (by decide) (List.mem_of_mem_take (List.mem_of_mem_drop hdm))
    · dsimp only [mkP]
      rw [hH_split, hH_eq, Nat.ofDigits_digits]
  have hcard_bij : (fixedPrefixPals j t pref).card = (S₀ ×ˢ digitTuples m).card := by
    symm
    exact Finset.card_bij (fun p _ => mkP p) hmkP_mem hmkP_inj
      (fun P hP => let ⟨p, hp, hEq⟩ := hmkP_surj P hP; ⟨p, hp, hEq⟩)
  refine ⟨by rw [hcard_bij, Finset.card_product, Finset.card_singleton, one_mul, card_digitTuples], ?_⟩
  intro r hr
  have hfilt_bij : ((fixedPrefixPals j t pref).filter (fun P => P % 11 = r)).card =
      ((S₀ ×ˢ digitTuples ws.length).filter
        (fun p => (baseVal + weightedSum ws p.2) % 11 = r)).card := by
    rw [hws_len]
    symm
    refine Finset.card_bij (fun p _ => mkP p) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hmkP_mem p hp.1, (hmkP_eq p hp.1).symm ▸ hp.2⟩
    · intro p₁ h₁ p₂ h₂ heq
      exact hmkP_inj p₁ (Finset.mem_filter.mp h₁).1 p₂ (Finset.mem_filter.mp h₂).1 heq
    · intro P hP
      rw [Finset.mem_filter] at hP
      obtain ⟨p, hp, rfl⟩ := hmkP_surj P hP.1
      refine ⟨p, Finset.mem_filter.mpr ⟨hp, ?_⟩, rfl⟩
      rw [← hmkP_eq p hp]
      exact hP.2
  rw [hfilt_bij, hcard_bij, ← hws_len]
  exact equidist_add_weights S₀ (fun _ => baseVal) ws 10 hws_nz hS₀_equidist r hr

/-! ### Section 2 root-width bounds and bin decomposition -/

/-- Lower-bin root span (`20 * P < s^2`): `1000 * k₂ < 752 * s + 1000 * k₁`. -/
lemma root_span_lower_bin (s P k₁ k₂ : ℕ) (hP : 20 * P < s ^ 2)
    (h1 : s ^ 2 ≤ 10 * (k₁ ^ 2 + P)) (h2 : k₂ ^ 2 + P < s ^ 2) (hlt : k₁ < k₂) :
    1000 * k₂ < 752 * s + 1000 * k₁ := by
  have _ := hlt
  by_contra hge
  push Not at hge
  have hs : 0 < s := by
    by_contra hs0
    have : s = 0 := by omega
    subst this; omega
  have hk1_sq : s ^ 2 < 20 * k₁ ^ 2 := by nlinarith
  have hdiff : 10 * k₂ ^ 2 < 9 * s ^ 2 + 10 * k₁ ^ 2 := by nlinarith
  have hsq : (752 * s + 1000 * k₁) ^ 2 ≤ (1000 * k₂) ^ 2 := Nat.pow_le_pow_left hge 2
  have hlin : 15040000 * s * k₁ < 3344960 * s ^ 2 := by nlinarith
  have hlin' : 47000 * k₁ < 10453 * s := by nlinarith
  have hsq' : (47000 * k₁) ^ 2 < (10453 * s) ^ 2 := by nlinarith
  nlinarith

/-- Upper-bin root span (valid for all `P` in the shell): `1000 * k₂ < 949 * s + 1000 * k₁`. -/
lemma root_span_upper_bin (s P k₁ k₂ : ℕ) (hs : 0 < s)
    (h1 : s ^ 2 ≤ 10 * (k₁ ^ 2 + P)) (h2 : k₂ ^ 2 + P < s ^ 2) :
    1000 * k₂ < 949 * s + 1000 * k₁ := by
  have _ := hs
  by_contra hge
  push Not at hge
  have hdiff : 10 * k₂ ^ 2 < 9 * s ^ 2 + 10 * k₁ ^ 2 := by nlinarith
  have hsq : (949 * s + 1000 * k₁) ^ 2 ≤ (1000 * k₂) ^ 2 := Nat.pow_le_pow_left hge 2
  nlinarith

/-- Leading-digit range for a palindrome of length `2j + 1`:
`(P % 10) * 10^(2j) ≤ P < (P % 10 + 1) * 10^(2j)`. -/
lemma pal_leading_digit_bounds (j P : ℕ) (hlo : 10 ^ (2 * j) ≤ P) (hhi : P < 10 ^ (2 * j + 1))
    (hpal : IsPal P) :
    (P % 10) * 10 ^ (2 * j) ≤ P ∧ P < (P % 10 + 1) * 10 ^ (2 * j) := by
  have hlen : (Nat.digits 10 P).length = 2 * j + 1 := by
    have h1 := (Nat.digits_length_le_iff (by decide : 1 < 10) P).mpr hhi
    have h2 := (Nat.lt_digits_length_iff (by decide : 1 < 10) P).mpr hlo
    omega
  have hPpos : 0 < P := lt_of_lt_of_le (by positivity) hlo
  have hDrev : (Nat.digits 10 P).reverse = Nat.digits 10 P :=
    List.Palindrome.reverse_eq hpal
  have hlast_eq : (Nat.digits 10 P)[2 * j]'(by omega) = P % 10 := by
    have h0 : (Nat.digits 10 P)[0]'(by omega) = P % 10 := by
      have := Nat.digits_def' (by decide : 1 < 10) hPpos
      simp [this]
    have hrev0 : (Nat.digits 10 P).reverse[0]'(by rw [List.length_reverse]; omega) =
        (Nat.digits 10 P)[0]'(by omega) := by simp [hDrev]
    rw [List.getElem_reverse] at hrev0
    have hidx : (Nat.digits 10 P).length - 1 - 0 = 2 * j := by omega
    have h1 : (Nat.digits 10 P)[2 * j]'(by omega) = (Nat.digits 10 P)[0]'(by omega) := by
      convert hrev0 using 2
      exact hidx.symm
    exact h1.trans h0
  let init := (Nat.digits 10 P).take (2 * j)
  have hinit_len : init.length = 2 * j := by dsimp only [init]; rw [List.length_take, hlen]; omega
  have hD_split : init ++ [P % 10] = Nat.digits 10 P := by
    apply List.ext_getElem
    · rw [List.length_append, List.length_singleton, hinit_len, hlen]
    · intro i hi1 hi2
      by_cases hij : i < 2 * j
      · rw [List.getElem_append_left (by omega)]
        simp [init, List.getElem_take]
      · have hi_eq : i = 2 * j := by omega
        subst hi_eq
        rw [List.getElem_append_right (by omega)]
        simp [hinit_len, hlast_eq]
  have hP_eq : P = Nat.ofDigits 10 init + (P % 10) * 10 ^ (2 * j) := by
    conv_lhs => rw [← Nat.ofDigits_digits 10 P, ← hD_split, Nat.ofDigits_append]
    simp [Nat.ofDigits_cons, hinit_len, mul_comm]
  have hinit_lt : Nat.ofDigits 10 init < 10 ^ (2 * j) := by
    rw [← hinit_len]
    exact ofDigits_lt_pow init (fun d hd => Nat.digits_lt_base (by decide) (List.mem_of_mem_take hd))
  have hmul_succ : (P % 10 + 1) * 10 ^ (2 * j) = 10 ^ (2 * j) + (P % 10) * 10 ^ (2 * j) := by ring
  constructor <;> omega

lemma oddLeadPals_zero_Icc : oddLeadPals 0 (Finset.Icc 1 9) = Finset.Icc 1 9 := by
  classical
  ext P
  simp only [oddLeadPals, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc,
    mul_zero, pow_zero, zero_add, pow_one]
  constructor
  · rintro ⟨⟨h1, h2⟩, -, -⟩; omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, by omega⟩, ?_, by omega, by omega⟩
    rw [IsPal, List.Palindrome.iff_reverse_eq]
    have hdig : Nat.digits 10 P = [P] := Nat.digits_of_lt 10 P (by omega) (by omega)
    rw [hdig]
    rfl

lemma card_oddLeadPals_Icc19 (j : ℕ) : (oddLeadPals j (Finset.Icc 1 9)).card = 9 * 10 ^ j := by
  cases j with
  | zero => rw [oddLeadPals_zero_Icc]; decide
  | succ k =>
    have h := (lemma2_1_block (k + 1) (Finset.Icc 1 9) (by omega)
      (by decide) (Finset.Subset.refl _)).1
    have h9 : (Finset.Icc 1 9).card = 9 := by decide
    rw [h, h9]

lemma oddLeadPals_Icc19_equidist (j r : ℕ) (hr : r < 11) :
    11 * ((oddLeadPals j (Finset.Icc 1 9)).filter (fun P => P % 11 = r)).card ≤
      (oddLeadPals j (Finset.Icc 1 9)).card + 11 := by
  cases j with
  | zero =>
    rw [oddLeadPals_zero_Icc]
    have h9 : (Finset.Icc 1 9).card = 9 := by decide
    have h1 := (lemma2_1_one_digit r hr).2
    rw [abs_le] at h1
    rw [h9]
    omega
  | succ k =>
    have h1 := (lemma2_1_block (k + 1) (Finset.Icc 1 9) (by omega)
      (by decide) (Finset.Subset.refl _)).2 r hr
    rw [abs_le] at h1
    omega

/-- Weighted sum of `rootClassesMod11 (P % 11)` over a finite set `U` whose residue counts
satisfy `11 * c_r ≤ |U| + 11 * err`. -/
lemma sum_rootClassesMod11_le_of_dev (U : Finset ℕ) (err : ℕ)
    (hdev : ∀ r < 11, 11 * (U.filter (fun P => P % 11 = r)).card ≤ U.card + 11 * err) :
    ∑ P ∈ U, rootClassesMod11 (P % 11) ≤ 5 * U.card + 55 * err := by
  have hgroup : ∑ P ∈ U, rootClassesMod11 (P % 11) =
      ∑ r ∈ Finset.range 11, (U.filter (fun P => P % 11 = r)).card * rootClassesMod11 r := by
    have hdecomp : U = (Finset.range 11).biUnion (fun r => U.filter (fun P => P % 11 = r)) := by
      ext P
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hP; exact ⟨P % 11, Nat.mod_lt P (by decide), hP, rfl⟩
      · rintro ⟨r, _, hP, _⟩; exact hP
    conv_lhs => rw [hdecomp]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hconst : ∀ P ∈ U.filter (fun P => P % 11 = r),
          rootClassesMod11 (P % 11) = rootClassesMod11 r := by
        intro P hP; rw [(Finset.mem_filter.mp hP).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro P h₁ h₂
      rw [Finset.mem_filter] at h₁ h₂
      exact hne (h₁.2.symm.trans h₂.2)
  have hmul11 : 11 * (∑ P ∈ U, rootClassesMod11 (P % 11)) ≤
      (U.card + 11 * err) * (∑ r ∈ Finset.range 11, rootClassesMod11 r) := by
    rw [hgroup, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr11 : r < 11 := Finset.mem_range.mp hr
    calc 11 * ((U.filter (fun P => P % 11 = r)).card * rootClassesMod11 r)
        = (11 * (U.filter (fun P => P % 11 = r)).card) * rootClassesMod11 r := by ring
      _ ≤ (U.card + 11 * err) * rootClassesMod11 r := Nat.mul_le_mul_right _ (hdev r hr11)
  rw [sum_rootClassesMod11] at hmul11
  omega

/-- **Theorem 2(a) (tight proof constant)**: keeping `M₁ = S/2 - 1` exact gives
`4400 * |shellE h| + (16544 * h + 41374) * S + 242000 * h + 242000 ≥ 99 * B` for `h ≥ 4`. -/
theorem theorem2_a_tight (h : ℕ) (hh : 4 ≤ h) :
    99 * B h ≤ 4400 * (shellE h).card + (16544 * h + 41374) * S h +
      242000 * h + 242000 := by
  classical
  have hh1 : 1 ≤ h := by omega
  have hh2 : 2 ≤ h := by omega
  let loB := 10 ^ (2 * h - 1)
  have hB10 : B h = 10 * loB := B_eq_ten_mul h hh1
  let T := (Finset.Ico loB (B h)).filter (fun n => n % 11 ∈ nonSqMod11)
  have hT_card : 9 * B h ≤ 22 * T.card + 110 := by
    have hge := card_Ico_nonSqMod11_ge loB (B h) (by omega)
    have hsub : B h - loB = 9 * loB := by omega
    rw [hsub] at hge
    change 5 * (9 * loB) ≤ 11 * T.card + 55 at hge
    omega
  have hlo_pos : 0 < loB := by dsimp only [loB]; positivity
  let TE := @Finset.filter ℕ InE (Classical.decPred _) T
  let TR := @Finset.filter ℕ InR (Classical.decPred _) T
  have hTE_sub : TE ⊆ shellE h := by
    intro n hn
    simp only [TE, T, Finset.mem_filter, Finset.mem_Ico] at hn
    simp only [shellE, Finset.mem_filter, Finset.mem_range]
    exact ⟨hn.1.1.2, by omega, hn.2⟩
  have hT_split : T.card ≤ (shellE h).card + TR.card := by
    have hdisj : Disjoint TE TR := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact h1.2.2 h2.2
    have hunion : T = TE ∪ TR := by
      ext n
      simp only [TE, TR, Finset.mem_union, Finset.mem_filter, InE]
      constructor
      · intro hn
        by_cases hR : InR n
        · exact Or.inr ⟨hn, hR⟩
        · have hn_pos : 0 < n := by
            rw [Finset.mem_filter, Finset.mem_Ico] at hn; omega
          exact Or.inl ⟨hn, hn_pos, hR⟩
      · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
    have hcard_eq : T.card = TE.card + TR.card := by
      conv_lhs => rw [hunion]
      exact Finset.card_union_of_disjoint hdisj
    have hle := Finset.card_le_card hTE_sub
    omega
  -- Define lower bin (`Bin1`) and upper bin (`Bin2`) of eligible palindromes
  let smallPals : Finset ℕ :=
    (Finset.range (h - 1)).biUnion (fun j => oddLeadPals j (Finset.Icc 1 9))
  let bin1 : Finset ℕ := smallPals ∪ oddLeadPals (h - 1) (Finset.Icc 1 4)
  let bin2 : Finset ℕ := oddLeadPals (h - 1) (Finset.Icc 5 9)
  have hsmall_disj : ∀ j₁ ∈ Finset.range (h - 1), ∀ j₂ ∈ Finset.range (h - 1), j₁ ≠ j₂ →
      Disjoint (oddLeadPals j₁ (Finset.Icc 1 9)) (oddLeadPals j₂ (Finset.Icc 1 9)) := by
    intro j₁ _ j₂ _ hne
    rw [Finset.disjoint_left]
    intro P h₁ h₂
    simp only [oddLeadPals, Finset.mem_filter, Finset.mem_Ico] at h₁ h₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 10 ^ (2 * j₁ + 1) ≤ 10 ^ (2 * j₂) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have : 10 ^ (2 * j₂ + 1) ≤ 10 ^ (2 * j₁) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hbin1_disj : Disjoint smallPals (oddLeadPals (h - 1) (Finset.Icc 1 4)) := by
    rw [Finset.disjoint_left]
    intro P h₁ h₂
    rw [Finset.mem_biUnion] at h₁
    rcases h₁ with ⟨j, hj, hPj⟩
    rw [Finset.mem_range] at hj
    simp only [oddLeadPals, Finset.mem_filter, Finset.mem_Ico] at hPj h₂
    have : 10 ^ (2 * j + 1) ≤ 10 ^ (2 * (h - 1)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsmall_card : smallPals.card + 1 = 10 ^ (h - 1) := by
    rw [Finset.card_biUnion hsmall_disj]
    have hsum : ∑ j ∈ Finset.range (h - 1), (oddLeadPals j (Finset.Icc 1 9)).card =
        ∑ j ∈ Finset.range (h - 1), 9 * 10 ^ j :=
      Finset.sum_congr rfl fun j _ => card_oddLeadPals_Icc19 j
    rw [hsum]
    have hgeom : ∀ m : ℕ, (∑ j ∈ Finset.range m, 9 * 10 ^ j) + 1 = 10 ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, pow_succ]
        omega
    exact hgeom (h - 1)
  have htop1_card : (oddLeadPals (h - 1) (Finset.Icc 1 4)).card = 4 * 10 ^ (h - 1) := by
    have h1 := (lemma2_1_block (h - 1) (Finset.Icc 1 4) (by omega)
      (by decide) (by decide)).1
    have h4 : (Finset.Icc 1 4).card = 4 := by decide
    rw [h1, h4]
  have hbin1_card : 2 * bin1.card + 2 = S h := by
    rw [Finset.card_union_of_disjoint hbin1_disj, htop1_card]
    have hS : S h = 10 * 10 ^ (h - 1) := by
      rw [S]
      have : h = (h - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    omega
  have hbin2_card : 2 * bin2.card = S h := by
    have h1 := (lemma2_1_block (h - 1) (Finset.Icc 5 9) (by omega)
      (by decide) (by decide)).1
    have h5 : (Finset.Icc 5 9).card = 5 := by decide
    have hS : S h = 10 * 10 ^ (h - 1) := by
      rw [S]
      have : h = (h - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    rw [h1, h5, hS]
    ring
  -- Check that every eligible palindrome lies in `bin1 ∪ bin2`
  have helig_sub : eligiblePals h ⊆ bin1 ∪ bin2 := by
    intro P hP
    simp only [eligiblePals, Finset.mem_filter, Finset.mem_range] at hP
    rcases hP with ⟨_, h10P, hpal, hP1, ⟨j, hj⟩⟩
    have hPlt : P < 10 ^ (2 * h - 1) := by omega
    have hlen_le : (Nat.digits 10 P).length ≤ 2 * h - 1 :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) P).mpr hPlt
    have hj_lt : j < h := by omega
    have hloP : 10 ^ (2 * j) ≤ P :=
      (Nat.lt_digits_length_iff (by decide : 1 < 10) P).mp (by omega)
    have hhiP : P < 10 ^ (2 * j + 1) :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) P).mp (by omega)
    have hmod_pos : 1 ≤ P % 10 := by
      have hbd := pal_leading_digit_bounds j P hloP hhiP hpal
      by_contra h0
      have h0' : P % 10 = 0 := by omega
      rw [h0', zero_add, one_mul] at hbd
      omega
    have hmod_le : P % 10 ≤ 9 := by omega
    by_cases hjtop : j = h - 1
    · subst hjtop
      by_cases hle4 : P % 10 ≤ 4
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        simp only [oddLeadPals, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
        exact ⟨⟨hloP, hhiP⟩, hpal, hmod_pos, hle4⟩
      · apply Finset.mem_union_right
        simp only [bin2, oddLeadPals, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
        exact ⟨⟨hloP, hhiP⟩, hpal, by omega, hmod_le⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [oddLeadPals, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
      exact ⟨⟨hloP, hhiP⟩, hpal, hmod_pos, hmod_le⟩
  -- Every `P ∈ bin1` satisfies `20 * P < B h`
  have hbin1_lt : ∀ P ∈ bin1, 20 * P < B h := by
    intro P hP
    rw [Finset.mem_union] at hP
    rcases hP with hsm | htop
    · rw [Finset.mem_biUnion] at hsm
      rcases hsm with ⟨j, hj, hPj⟩
      rw [Finset.mem_range] at hj
      simp only [oddLeadPals, Finset.mem_filter, Finset.mem_Ico] at hPj
      have hpow : 10 ^ (2 * j + 1) ≤ 10 ^ (2 * h - 3) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hB_split : B h = 1000 * 10 ^ (2 * h - 3) := by
        rw [B_eq_pow_two_mul]
        have : 2 * h = (2 * h - 3) + 3 := by omega
        conv_lhs => rw [this, pow_add]
        ring
      omega
    · simp only [oddLeadPals, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at htop
      have hbd := pal_leading_digit_bounds (h - 1) P htop.1.1 htop.1.2 htop.2.1
      have hle4 : P % 10 + 1 ≤ 5 := by omega
      have hP_lt : P < 5 * 10 ^ (2 * (h - 1)) :=
        lt_of_lt_of_le hbd.2 (Nat.mul_le_mul_right _ hle4)
      have hB_split : B h = 100 * 10 ^ (2 * (h - 1)) := by
        rw [B_eq_pow_two_mul]
        have : 2 * h = 2 * (h - 1) + 2 := by omega
        conv_lhs => rw [this, pow_add]
        ring
      omega
  -- Residue-class deviation bounds on `bin1` (deviation ≤ h) and `bin2` (deviation ≤ 1)
  have hbin1_dev : ∀ r < 11, 11 * (bin1.filter (fun P => P % 11 = r)).card ≤ bin1.card + 11 * h := by
    intro r hr
    have hbin1_filt_disj : Disjoint (smallPals.filter (fun P => P % 11 = r))
        ((oddLeadPals (h - 1) (Finset.Icc 1 4)).filter (fun P => P % 11 = r)) := by
      rw [Finset.disjoint_left]
      intro P h₁ h₂
      exact Finset.disjoint_left.mp hbin1_disj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1
    rw [Finset.filter_union, Finset.card_union_of_disjoint hbin1_filt_disj,
      Finset.card_union_of_disjoint hbin1_disj]
    have hsm_filt : (smallPals.filter (fun P => P % 11 = r)).card =
        ∑ j ∈ Finset.range (h - 1),
          ((oddLeadPals j (Finset.Icc 1 9)).filter (fun P => P % 11 = r)).card := by
      rw [Finset.filter_biUnion, Finset.card_biUnion]
      intro j₁ h₁ j₂ h₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro P hP₁ hP₂
      exact Finset.disjoint_left.mp (hsmall_disj j₁ h₁ j₂ h₂ hne)
        (Finset.mem_filter.mp hP₁).1 (Finset.mem_filter.mp hP₂).1
    have hsm_dev : 11 * (smallPals.filter (fun P => P % 11 = r)).card ≤
        smallPals.card + 11 * (h - 1) := by
      rw [hsm_filt, Finset.mul_sum, Finset.card_biUnion hsmall_disj]
      calc ∑ j ∈ Finset.range (h - 1),
              11 * ((oddLeadPals j (Finset.Icc 1 9)).filter (fun P => P % 11 = r)).card
          ≤ ∑ j ∈ Finset.range (h - 1), ((oddLeadPals j (Finset.Icc 1 9)).card + 11) :=
            Finset.sum_le_sum fun j _ => oddLeadPals_Icc19_equidist j r hr
        _ = (∑ j ∈ Finset.range (h - 1), (oddLeadPals j (Finset.Icc 1 9)).card) +
              11 * (h - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    have htop_dev : 11 * ((oddLeadPals (h - 1) (Finset.Icc 1 4)).filter
        (fun P => P % 11 = r)).card ≤
        (oddLeadPals (h - 1) (Finset.Icc 1 4)).card + 11 := by
      have h1 := (lemma2_1_block (h - 1) (Finset.Icc 1 4) (by omega)
        (by decide) (by decide)).2 r hr
      rw [abs_le] at h1
      omega
    omega
  have hbin2_dev : ∀ r < 11, 11 * (bin2.filter (fun P => P % 11 = r)).card ≤ bin2.card + 11 * 1 := by
    intro r hr
    have h1 := (lemma2_1_block (h - 1) (Finset.Icc 5 9) (by omega)
      (by decide) (by decide)).2 r hr
    rw [abs_le] at h1
    dsimp only [bin2]
    omega
  have hsum_g1 : ∑ P ∈ bin1, rootClassesMod11 (P % 11) ≤ 5 * bin1.card + 55 * h :=
    sum_rootClassesMod11_le_of_dev bin1 h hbin1_dev
  have hsum_g2 : ∑ P ∈ bin2, rootClassesMod11 (P % 11) ≤ 5 * bin2.card + 55 := by
    simpa using sum_rootClassesMod11_le_of_dev bin2 1 hbin2_dev
  -- Bound `|T ∩ R|` via injective assignment into `pairs1 ∪ pairs2`
  let rootsOf (P : ℕ) : Finset ℕ :=
    (Finset.range (S h)).filter
      (fun k => B h ≤ 10 * (k ^ 2 + P) ∧ k ^ 2 + P < B h ∧ (k ^ 2 + P) % 11 ∈ nonSqMod11)
  let pairs1 := bin1.sigma rootsOf
  let pairs2 := bin2.sigma rootsOf
  have hTR_le : TR.card ≤ pairs1.card + pairs2.card := by
    have hex : ∀ n ∈ TR, ∃ p ∈ pairs1 ∪ pairs2, p.2 ^ 2 + p.1 = n := by
      intro n hn
      rw [Finset.mem_filter] at hn
      rcases hn with ⟨hnT, ⟨k, P, hP, hsum⟩⟩
      rw [Finset.mem_filter, Finset.mem_Ico] at hnT
      rcases hnT with ⟨⟨hlo, hhi⟩, hmod⟩
      have ⟨hodd, hP1, h10P⟩ := eligible_pal_of_lt_B h n k P hh1 hhi hmod hP hsum
      have hPltB : P < B h := by omega
      have hPel : P ∈ eligiblePals h := by
        simp only [eligiblePals, Finset.mem_filter, Finset.mem_range]
        exact ⟨hPltB, h10P, hP, hP1, hodd⟩
      have hPbin := helig_sub hPel
      have hklt : k < S h := by
        have hksq : k ^ 2 < S h ^ 2 := by rw [← B_eq_S_sq]; omega
        by_contra hkge
        push Not at hkge
        have := Nat.pow_le_pow_left hkge 2
        omega
      have hkmem : k ∈ rootsOf P := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨hklt, by omega, by omega, hsum.symm ▸ hmod⟩
      refine ⟨⟨P, k⟩, ?_, hsum⟩
      rw [Finset.mem_union] at hPbin ⊢
      rcases hPbin with h1 | h2
      · exact Or.inl (Finset.mem_sigma.mpr ⟨h1, hkmem⟩)
      · exact Or.inr (Finset.mem_sigma.mpr ⟨h2, hkmem⟩)
    choose f hf_mem hf_eq using hex
    have hcard_u : TR.card ≤ (pairs1 ∪ pairs2).card :=
      Finset.card_le_card_of_injOn (fun n => if hn : n ∈ TR then f n hn else ⟨0, 0⟩)
        (fun n hn => by
          have hn' : n ∈ TR := Finset.mem_coe.mp hn
          simp only [hn', ↓reduceDIte]
          exact Finset.mem_coe.mpr (hf_mem n hn'))
        (fun n₁ h₁ n₂ h₂ heq => by
          have h₁' : n₁ ∈ TR := Finset.mem_coe.mp h₁
          have h₂' : n₂ ∈ TR := Finset.mem_coe.mp h₂
          simp only [h₁', h₂', ↓reduceDIte] at heq
          rw [← hf_eq n₁ h₁', ← hf_eq n₂ h₂', heq])
    exact le_trans hcard_u (Finset.card_union_le pairs1 pairs2)
  -- Per-palindrome root-count bounds in `bin1` and `bin2`
  have hroots_decomp : ∀ P, (rootsOf P).card =
      ∑ a ∈ (Finset.range 11).filter (fun a => (a ^ 2 + P % 11) % 11 ∈ nonSqMod11),
        ((rootsOf P).filter (fun k => k % 11 = a)).card := by
    intro P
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
      · rintro ⟨a, _, hk, _⟩; exact hk
    conv_lhs => rw [hsplit]
    rw [Finset.card_biUnion]
    intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [Finset.mem_filter] at hk₁ hk₂
    exact hne (hk₁.2.symm.trans hk₂.2)
  have hfiber1 : ∀ P ∈ bin1,
      11000 * (rootsOf P).card ≤ rootClassesMod11 (P % 11) * (752 * S h + 11000) := by
    intro P hP
    rw [hroots_decomp P, Finset.mul_sum]
    calc ∑ a ∈ (Finset.range 11).filter (fun a => (a ^ 2 + P % 11) % 11 ∈ nonSqMod11),
            11000 * ((rootsOf P).filter (fun k => k % 11 = a)).card
        ≤ ∑ _a ∈ (Finset.range 11).filter (fun a => (a ^ 2 + P % 11) % 11 ∈ nonSqMod11),
            (752 * S h + 11000) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha11 : a < 11 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
          have hb := card_roots_mod11_le (rootsOf P) (752 * S h) 1000 a ha11 (by
            intro k₁ hk₁ k₂ hk₂ hlt
            rw [Finset.mem_filter] at hk₁ hk₂
            have hPlt : 20 * P < S h ^ 2 := by rw [← B_eq_S_sq]; exact hbin1_lt P hP
            have h1 : S h ^ 2 ≤ 10 * (k₁ ^ 2 + P) := by rw [← B_eq_S_sq]; exact hk₁.2.1
            have h2 : k₂ ^ 2 + P < S h ^ 2 := by rw [← B_eq_S_sq]; exact hk₂.2.2.1
            exact root_span_lower_bin (S h) P k₁ k₂ hPlt h1 h2 hlt)
          linarith
      _ = rootClassesMod11 (P % 11) * (752 * S h + 11000) := by
          rw [Finset.sum_const, smul_eq_mul]; rfl
  have hfiber2 : ∀ P ∈ bin2,
      11000 * (rootsOf P).card ≤ rootClassesMod11 (P % 11) * (949 * S h + 11000) := by
    intro P hP
    rw [hroots_decomp P, Finset.mul_sum]
    calc ∑ a ∈ (Finset.range 11).filter (fun a => (a ^ 2 + P % 11) % 11 ∈ nonSqMod11),
            11000 * ((rootsOf P).filter (fun k => k % 11 = a)).card
        ≤ ∑ _a ∈ (Finset.range 11).filter (fun a => (a ^ 2 + P % 11) % 11 ∈ nonSqMod11),
            (949 * S h + 11000) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha11 : a < 11 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
          have hb := card_roots_mod11_le (rootsOf P) (949 * S h) 1000 a ha11 (by
            intro k₁ hk₁ k₂ hk₂ _
            rw [Finset.mem_filter] at hk₁ hk₂
            have h1 : S h ^ 2 ≤ 10 * (k₁ ^ 2 + P) := by rw [← B_eq_S_sq]; exact hk₁.2.1
            have h2 : k₂ ^ 2 + P < S h ^ 2 := by rw [← B_eq_S_sq]; exact hk₂.2.2.1
            exact root_span_upper_bin (S h) P k₁ k₂ (S_pos h) h1 h2)
          linarith
      _ = rootClassesMod11 (P % 11) * (949 * S h + 11000) := by
          rw [Finset.sum_const, smul_eq_mul]; rfl
  have hpairs1_le : 11000 * pairs1.card ≤ (5 * bin1.card + 55 * h) * (752 * S h + 11000) := by
    rw [Finset.card_sigma, Finset.mul_sum]
    calc ∑ P ∈ bin1, 11000 * (rootsOf P).card
        ≤ ∑ P ∈ bin1, rootClassesMod11 (P % 11) * (752 * S h + 11000) := Finset.sum_le_sum hfiber1
      _ = (∑ P ∈ bin1, rootClassesMod11 (P % 11)) * (752 * S h + 11000) := by
          rw [← Finset.sum_mul]
      _ ≤ (5 * bin1.card + 55 * h) * (752 * S h + 11000) :=
          Nat.mul_le_mul_right _ hsum_g1
  have hpairs2_le : 11000 * pairs2.card ≤ (5 * bin2.card + 55) * (949 * S h + 11000) := by
    rw [Finset.card_sigma, Finset.mul_sum]
    calc ∑ P ∈ bin2, 11000 * (rootsOf P).card
        ≤ ∑ P ∈ bin2, rootClassesMod11 (P % 11) * (949 * S h + 11000) := Finset.sum_le_sum hfiber2
      _ = (∑ P ∈ bin2, rootClassesMod11 (P % 11)) * (949 * S h + 11000) := by
          rw [← Finset.sum_mul]
      _ ≤ (5 * bin2.card + 55) * (949 * S h + 11000) :=
          Nat.mul_le_mul_right _ hsum_g2
  have hBsq : B h = S h ^ 2 := B_eq_S_sq h
  nlinarith

/-- **Theorem 2(a) (source statement constant)**: for `h ≥ 4`,
`400 * |shellE h| + (1504 * h + 3898) * S + 22000 * h + 24000 ≥ 9 * B` (exact match to
the companion write-up's `(9/400) B - [5S + 55(h + 1) + 5 + 5(0.752 h + 0.949) S]`
cleared by `400`). -/
theorem theorem2_a_source (h : ℕ) (hh : 4 ≤ h) :
    9 * B h ≤ 400 * (shellE h).card + (1504 * h + 3898) * S h +
      22000 * h + 24000 := by
  have ht := theorem2_a_tight h hh
  linarith

/-- **Theorem 2(a) (`liminf` corollary)**: the `liminf`, over even `D`, of the share of
`D`-digit integers in `E` is at least `1/40`. -/
theorem theorem2_a_liminf :
    (1 / 40 : ℝ) ≤ Filter.liminf (fun h : ℕ => digitShare (2 * h)) Filter.atTop := by
  classical
  apply le_liminf_atTop_of_eventually_ge
  · intro h; exact digitShare_le_one (2 * h)
  · intro b hb
    have hε : 0 < (1 / 40 : ℝ) - b := by linarith
    obtain ⟨M, hM⟩ := exists_nat_gt ((52000 / 360 : ℝ) / ((1 / 40 : ℝ) - b))
    rw [Filter.eventually_atTop]
    refine ⟨max 4 M, fun h hh => ?_⟩
    have hh4 : 4 ≤ h := le_trans (le_max_left _ _) hh
    have hh1 : 1 ≤ h := by omega
    have hMh : M ≤ h := le_trans (le_max_right _ _) hh
    rw [digitShare, ← shellE_eq_Ico_filter h hh1]
    have h2a := theorem2_a_source h hh4
    have h2a_r : (9 * (B h : ℝ) : ℝ) ≤
        400 * ((shellE h).card : ℝ) + (1504 * (h : ℝ) + 3898) * (S h : ℝ) +
          22000 * (h : ℝ) + 24000 := by
      exact_mod_cast h2a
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
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have h1_le_h : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    have h1_le_S : (1 : ℝ) ≤ (S h : ℝ) := by exact_mod_cast S_pos h
    have hsq_le_S : (h : ℝ) * (h : ℝ) ≤ (S h : ℝ) := by
      have := sq_le_ten_pow h
      rw [sq] at this
      exact_mod_cast this
    have hM_lt_h : (52000 / 360 : ℝ) / ((1 / 40 : ℝ) - b) < (h : ℝ) :=
      lt_of_lt_of_le hM (by exact_mod_cast hMh)
    have herr : (52000 / 360 : ℝ) < (h : ℝ) * ((1 / 40 : ℝ) - b) :=
      (div_lt_iff₀ hε).mp hM_lt_h
    have herr_B : (52000 : ℝ) * (h : ℝ) * (S h : ℝ) <
        360 * ((1 / 40 : ℝ) - b) * (B h : ℝ) := by
      rw [hB_sq]
      nlinarith
    have hbrack : (1504 * (h : ℝ) + 3898) * (S h : ℝ) + 22000 * (h : ℝ) + 24000 ≤
        52000 * (h : ℝ) * (S h : ℝ) := by
      nlinarith
    rw [hden_eq, le_div_iff₀ (by positivity)]
    linarith

end SquarePlusPalindromePositiveShare
