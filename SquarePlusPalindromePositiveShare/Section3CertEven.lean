/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Finset.Interval
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Section 3 Pure-Kernel Certificate (Even Digit Lengths `D = 2h`)

Pure-kernel (`rfl`, zero `native_decide`, zero `sorry`) arithmetic certificate for the
10-band × 110-residue partition bound of Theorem 2(b) along even digit lengths `D = 2h`.
Generated and checked by AI systems.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SquarePlusPalindromePositiveShare.Sec3Cert

structure Dig9 where
  d1 : Nat
  d2 : Nat
  d3 : Nat
  d4 : Nat
  d5 : Nat
  d6 : Nat
  d7 : Nat
  d8 : Nat
  d9 : Nat
  deriving DecidableEq

def Dig9.get (a : Dig9) : Nat → Nat
  | 1 => a.d1 | 2 => a.d2 | 3 => a.d3 | 4 => a.d4 | 5 => a.d5
  | 6 => a.d6 | 7 => a.d7 | 8 => a.d8 | 9 => a.d9 | _ => 0

def gridPt (left p_lo p_hi : Nat) : Nat :=
  min (max left p_lo) p_hi

def validWit (scale numDen left right p_lo p_hi t b : Nat) : Bool :=
  let pt := gridPt left p_lo p_hi
  Nat.ble (scale * (right - pt)) (numDen * (t * t)) &&
  Nat.ble (numDen * (b * b)) (scale * (left - pt)) &&
  Nat.ble b t

def checkRange10Aux (scale left right step baseA : Nat) :
    List (Nat × Nat) → Nat → Nat → Option Nat
  | [], d, acc => if d == 10 then some acc else none
  | (t, b) :: xs, d, acc =>
    let a := baseA + d
    if validWit scale 1 left right (step * a) (step * (a + 1)) t b then
      checkRange10Aux scale left right step baseA xs (d + 1) (acc + (t - b))
    else none

def checkRange10 (scale left right step baseA : Nat) (wits : List (Nat × Nat)) : Option Nat :=
  checkRange10Aux scale left right step baseA wits 0 0

lemma checkRange10Aux_sound (scale left right step baseA : Nat) :
    ∀ (wits : List (Nat × Nat)) (d acc S : Nat),
      checkRange10Aux scale left right step baseA wits d acc = some S →
      d + wits.length = 10 ∧
      (∀ i < wits.length,
        let p := wits.getD i (0, 0)
        validWit scale 1 left right (step * (baseA + d + i)) (step * (baseA + d + i + 1)) p.1 p.2 = true) ∧
      acc + ∑ i ∈ Finset.range wits.length, ((wits.getD i (0, 0)).1 - (wits.getD i (0, 0)).2) = S := by
  intro wits
  induction wits with
  | nil =>
    intro d acc S h
    simp only [checkRange10Aux] at h
    split at h
    · rename_i hd
      have hd10 : d = 10 := by simpa using hd
      injection h with hS
      refine ⟨by simp [hd10], fun i hi => by simp at hi, by simp [hS]⟩
    · cases h
  | cons p xs ih =>
    intro d acc S h
    rcases p with ⟨t, b⟩
    simp only [checkRange10Aux] at h
    split at h
    · rename_i hval
      have ⟨hlen, hall, hsum⟩ := ih (d + 1) (acc + (t - b)) S h
      refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
          simpa [Nat.add_assoc] using hval
        | succ j =>
          have hj : j < xs.length := by simp only [List.length_cons] at hi; omega
          have := hall j hj
          have h1 : baseA + d + (j + 1) = baseA + (d + 1) + j := by omega
          have h2 : baseA + d + (j + 1) + 1 = baseA + (d + 1) + j + 1 := by omega
          simpa [h1, h2] using this
      · simp only [List.length_cons, Finset.sum_range_succ']
        have h0 : ((t, b) :: xs).getD 0 (0, 0) = (t, b) := rfl
        have hs : ∀ i, ((t, b) :: xs).getD (i + 1) (0, 0) = xs.getD i (0, 0) := fun _ => rfl
        simp only [h0, hs]
        omega
    · cases h

lemma checkRange10_sound (scale left right step baseA : Nat) (wits : List (Nat × Nat)) (S : Nat)
    (h : checkRange10 scale left right step baseA wits = some S) :
    (∀ d < 10,
      let p := wits.getD d (0, 0)
      validWit scale 1 left right (step * (baseA + d)) (step * (baseA + d + 1)) p.1 p.2 = true) ∧
    ∑ d ∈ Finset.range 10, ((wits.getD d (0, 0)).1 - (wits.getD d (0, 0)).2) = S := by
  have ⟨hlen, hall, hsum⟩ := checkRange10Aux_sound scale left right step baseA wits 0 0 S h
  have hlen10 : wits.length = 10 := by omega
  refine ⟨fun d hd => ?_, ?_⟩
  · have := hall d (by omega)
    simpa using this
  · rw [← hlen10]; simpa using hsum

lemma validWit_eq_of_eq {sc nd l l' r r' p1 p1' p2 p2' t t' b b' : Nat}
    (h : validWit sc nd l' r' p1' p2' t' b' = true)
    (hl : l = l') (hr : r = r') (hp1 : p1 = p1') (hp2 : p2 = p2')
    (ht : t = t') (hb : b = b') :
    validWit sc nd l r p1 p2 t b = true := by
  subst hl; subst hr; subst hp1; subst hp2; subst ht; subst hb
  exact h

lemma checkRange10_t0_bridge
    {sc l l' r r' step baseA baseA' S reT reB t2T t2B target : Nat}
    {wits wits' : List (Nat × Nat)}
    (hc : checkRange10 sc l' r' step baseA' wits' = some S)
    (reT' reB' t2T' t2B' target' : Nat)
    (hl : l = l') (hr : r = r') (hb : baseA = baseA') (hw : wits = wits')
    (hreT : reT = reT') (hreB : reB = reB')
    (ht2T : t2T = t2T') (ht2B : t2B = t2B') (htgt : target = target')
    (hsum : (reT' - reB') + (t2T' - t2B') + S = target') :
    (∀ d < 10,
      let p := wits.getD d (0, 0)
      validWit sc 1 l r (step * (baseA + d)) (step * (baseA + d + 1)) p.1 p.2 = true) ∧
    (reT - reB) + (t2T - t2B) +
    ∑ d ∈ Finset.range 10, ((wits.getD d (0, 0)).1 - (wits.getD d (0, 0)).2) = target := by
  rw [hl, hr, hb, hw, hreT, hreB, ht2T, ht2B, htgt]
  have h := checkRange10_sound sc l' r' step baseA' wits' S hc
  exact ⟨h.1, (congrArg (fun x => (reT' - reB') + (t2T' - t2B') + x) h.2).trans hsum⟩

lemma checkRange10_t1_bridge
    {sc l l' r r' step baseA baseA' S roT roB target : Nat}
    {wits wits' : List (Nat × Nat)}
    (hc : checkRange10 sc l' r' step baseA' wits' = some S)
    (roT' roB' target' : Nat)
    (hl : l = l') (hr : r = r') (hb : baseA = baseA') (hw : wits = wits')
    (hroT : roT = roT') (hroB : roB = roB') (htgt : target = target')
    (hsum : (roT' - roB') + S = target') :
    (∀ d < 10,
      let p := wits.getD d (0, 0)
      validWit sc 1 l r (step * (baseA + d)) (step * (baseA + d + 1)) p.1 p.2 = true) ∧
    (roT - roB) +
    ∑ d ∈ Finset.range 10, ((wits.getD d (0, 0)).1 - (wits.getD d (0, 0)).2) = target := by
  rw [hl, hr, hb, hw, hroT, hroB, htgt]
  have h := checkRange10_sound sc l' r' step baseA' wits' S hc
  exact ⟨h.1, (congrArg (fun x => (roT' - roB') + x) h.2).trans hsum⟩

def c11Even (tgt : Nat) : Nat :=
  match tgt % 11 with
  | 0 => 1
  | 1 | 3 | 4 | 5 | 9 => 2
  | _ => 0

def c10 (tgt s : Nat) : Nat :=
  match (tgt + 10 - s % 10) % 10 with
  | 0 | 5 => 1
  | 1 | 4 | 6 | 9 => 2
  | _ => 0

def cellOcc (ev od : Dig9) (tgt : Nat) : Nat :=
  let m11 := c11Even tgt
  c10 tgt 1 * (ev.d1 * m11 + od.d1) +
  c10 tgt 2 * (ev.d2 * m11 + od.d2) +
  c10 tgt 3 * (ev.d3 * m11 + od.d3) +
  c10 tgt 4 * (ev.d4 * m11 + od.d4) +
  c10 tgt 5 * (ev.d5 * m11 + od.d5) +
  c10 tgt 6 * (ev.d6 * m11 + od.d6) +
  c10 tgt 7 * (ev.d7 * m11 + od.d7) +
  c10 tgt 8 * (ev.d8 * m11 + od.d8) +
  c10 tgt 9 * (ev.d9 * m11 + od.d9)

lemma cellOcc_eq_sum (ev od : Dig9) (tgt : Nat) :
    cellOcc ev od tgt =
      ∑ s ∈ Finset.Icc 1 9, c10 tgt s * (ev.get s * c11Even tgt + od.get s) := by
  have hIcc : Finset.Icc 1 9 = {1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Dig9.get, cellOcc]
  omega

def bandMissMod10 (ev od : Dig9) (r10 : Nat) : Nat :=
  let rec loop (q acc : Nat) : Nat :=
    match q with
    | 0 => acc
    | k + 1 =>
      let tgt := 10 * k + r10
      loop k (acc + (9000000 - cellOcc ev od tgt))
  loop 11 0

lemma bandMissMod10_loop_eq (ev od : Dig9) (r10 : Nat) :
    ∀ q acc, bandMissMod10.loop ev od r10 q acc =
      acc + ∑ k ∈ Finset.range q, (9000000 - cellOcc ev od (10 * k + r10)) := by
  intro q
  induction q with
  | zero => intro acc; simp [bandMissMod10.loop]
  | succ n ih =>
    intro acc
    simp only [bandMissMod10.loop, ih, Finset.sum_range_succ]
    omega

lemma bandMissMod10_eq_sum (ev od : Dig9) (r10 : Nat) :
    bandMissMod10 ev od r10 =
      ∑ k ∈ Finset.range 11, (9000000 - cellOcc ev od (10 * k + r10)) := by
  simpa [bandMissMod10] using bandMissMod10_loop_eq ev od r10 11 0

def bandMiss (ev od : Dig9) : Nat :=
  bandMissMod10 ev od 0 + bandMissMod10 ev od 1 + bandMissMod10 ev od 2 +
  bandMissMod10 ev od 3 + bandMissMod10 ev od 4 + bandMissMod10 ev od 5 +
  bandMissMod10 ev od 6 + bandMissMod10 ev od 7 + bandMissMod10 ev od 8 +
  bandMissMod10 ev od 9

lemma bandMiss_eq_sum (ev od : Dig9) :
    bandMiss ev od = ∑ tgt ∈ Finset.range 110, (9000000 - cellOcc ev od tgt) := by
  have h10 : ∑ r10 ∈ Finset.range 10, bandMissMod10 ev od r10 = bandMiss ev od := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bandMiss]
  rw [← h10]
  simp_rw [bandMissMod10_eq_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun tgt _ => (tgt % 10, tgt / 10)) ?_ ?_ ?_ ?_
  · intro tgt ht
    rw [Finset.mem_range] at ht
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨Nat.mod_lt _ (by decide), by omega⟩
  · intro t1 _ t2 _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2
    omega
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    refine ⟨10 * p.2 + p.1, Finset.mem_range.mpr (by omega), ?_⟩
    exact Prod.ext (by omega) (by omega)
  · intro tgt _
    have hEq : 10 * (tgt / 10) + tgt % 10 = tgt := by omega
    rw [hEq]

/-! ### Even parity (`D = 2h`) witness tables and pure-kernel verification -/

def evT0_0_1 : List (Nat × Nat) := [(300000,0), (282843,0), (264576,0), (244949,0), (223607,0), (200000,0), (173206,0), (141422,0), (100000,0), (0,0)]
def evT1_0_1 : List (Nat × Nat) := [(423084,298328), (421901,296647), (420714,294957), (419524,293257), (418331,291547), (417134,289827), (415933,288097), (414729,286356), (413522,284604), (412311,282842)]
theorem evT0_0_1_ok : checkRange10 100000000 1000 1900 100 10 evT0_0_1 = some 1930603 := rfl
theorem evT1_0_1_ok : checkRange10 100000000 1000 1900 10 10 evT1_0_1 = some 1270721 := rfl
def evT0_0_2 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_0_2 : List (Nat × Nat) := [(411097,281069), (409879,279284), (408657,277488), (407431,275680), (406202,273861), (404970,272029), (403733,270185), (402493,268328), (401249,266458), (400000,264575)]
theorem evT0_0_2_ok : checkRange10 100000000 1000 1900 100 20 evT0_0_2 = some 0 := rfl
theorem evT1_0_2_ok : checkRange10 100000000 1000 1900 10 20 evT1_0_2 = some 1326754 := rfl
def evT0_0_3 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_0_3 : List (Nat × Nat) := [(398749,262678), (397493,260768), (396233,258843), (394969,256904), (393701,254950), (392429,252982), (391153,250998), (389872,248997), (388588,246981), (387299,244948)]
theorem evT0_0_3_ok : checkRange10 100000000 1000 1900 100 30 evT0_0_3 = some 0 := rfl
theorem evT1_0_3_ok : checkRange10 100000000 1000 1900 10 30 evT1_0_3 = some 1391437 := rfl
def evT0_0_4 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_0_4 : List (Nat × Nat) := [(386006,242899), (384708,240831), (383406,238746), (382100,236643), (380789,234520), (379474,232379), (378154,230217), (376829,228035), (375500,225831), (374166,223606)]
theorem evT0_0_4_ok : checkRange10 100000000 1000 1900 100 40 evT0_0_4 = some 0 := rfl
theorem evT1_0_4_ok : checkRange10 100000000 1000 1900 10 40 evT1_0_4 = some 1467425 := rfl
def evT0_0_5 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_0_5 : List (Nat × Nat) := [(372828,221359), (371484,219089), (370136,216794), (368782,214476), (367424,212132), (366061,209761), (364692,207364), (363319,204939), (361940,202484), (360556,200000)]
theorem evT0_0_5_ok : checkRange10 100000000 1000 1900 100 50 evT0_0_5 = some 0 := rfl
theorem evT1_0_5_ok : checkRange10 100000000 1000 1900 10 50 evT1_0_5 = some 1558824 := rfl
def evT0_0_6 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_0_6 : List (Nat × Nat) := [(359166,197484), (357771,194935), (356371,192353), (354965,189736), (353554,187082), (352137,184390), (350714,181659), (349285,178885), (347851,176068), (346411,173205)]
theorem evT0_0_6_ok : checkRange10 100000000 1000 1900 100 60 evT0_0_6 = some 0 := rfl
theorem evT1_0_6_ok : checkRange10 100000000 1000 1900 10 60 evT1_0_6 = some 1672428 := rfl
def evT0_0_7 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_0_7 : List (Nat × Nat) := [(344964,170293), (343512,167332), (342053,164316), (340588,161245), (339117,158113), (337639,154919), (336155,151657), (334665,148323), (333167,144913), (331663,141421)]
theorem evT0_0_7_ok : checkRange10 100000000 1000 1900 100 70 evT0_0_7 = some 0 := rfl
theorem evT1_0_7_ok : checkRange10 100000000 1000 1900 10 70 evT1_0_7 = some 1820991 := rfl
def evT0_0_8 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_0_8 : List (Nat × Nat) := [(330152,137840), (328634,134164), (327109,130384), (325577,126491), (324038,122474), (322491,118321), (320937,114017), (319375,109544), (317805,104880), (316228,100000)]
theorem evT0_0_8_ok : checkRange10 100000000 1000 1900 100 80 evT0_0_8 = some 0 := rfl
theorem evT1_0_8_ok : checkRange10 100000000 1000 1900 10 80 evT1_0_8 = some 2034231 := rfl
def evT0_0_9 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_0_9 : List (Nat × Nat) := [(314643,94868), (313050,89442), (311449,83666), (309839,77459), (308221,70710), (306595,63245), (304960,54772), (303316,44721), (301663,31622), (300000,0)]
theorem evT0_0_9_ok : checkRange10 100000000 1000 1900 100 90 evT0_0_9 = some 0 := rfl
theorem evT1_0_9_ok : checkRange10 100000000 1000 1900 10 90 evT1_0_9 = some 2463231 := rfl
def evSumB0 : Dig9 := ⟨2064489,134332,134785,135242,135704,136171,136645,137124,137610⟩
def odSumB0 : Dig9 := ⟨1404165,1460198,1524881,1600869,1692268,1805872,1954435,2167675,2596675⟩
theorem evMiss_0_eq : bandMiss evSumB0 odSumB0 = 0 := rfl
def evT0_1_1 : List (Nat × Nat) := [(412311,282842), (400000,264575), (387299,244948), (374166,223606), (360556,200000), (346411,173205), (331663,141421), (316228,100000), (300000,0), (300000,0)]
def evT1_1_1 : List (Nat × Nat) := [(518653,423083), (517688,421900), (516721,420713), (515752,419523), (514782,418330), (513810,417133), (512836,415932), (511860,414728), (510882,413521), (509902,412310)]
theorem evT0_1_1_ok : checkRange10 100000000 1900 2800 100 10 evT0_1_1 = some 1898037 := rfl
theorem evT1_1_1_ok : checkRange10 100000000 1900 2800 10 10 evT1_1_1 = some 965713 := rfl
def evT0_1_2 : List (Nat × Nat) := [(282843,0), (264576,0), (244949,0), (223607,0), (200000,0), (173206,0), (141422,0), (100000,0), (0,0), (0,0)]
def evT1_1_2 : List (Nat × Nat) := [(508921,411096), (507938,409878), (506952,408656), (505965,407430), (504976,406201), (503985,404969), (502992,403732), (501997,402492), (501000,401248), (500000,400000)]
theorem evT0_1_2_ok : checkRange10 100000000 1900 2800 100 20 evT0_1_2 = some 1630603 := rfl
theorem evT1_1_2_ok : checkRange10 100000000 1900 2800 10 20 evT1_1_2 = some 989024 := rfl
def evT0_1_3 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_1_3 : List (Nat × Nat) := [(498999,398748), (497996,397492), (496991,396232), (495984,394968), (494975,393700), (493964,392428), (492951,391152), (491935,389871), (490918,388587), (489898,387298)]
theorem evT0_1_3_ok : checkRange10 100000000 1900 2800 100 30 evT0_1_3 = some 0 := rfl
theorem evT1_1_3_ok : checkRange10 100000000 1900 2800 10 30 evT1_1_3 = some 1014135 := rfl
def evT0_1_4 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_1_4 : List (Nat × Nat) := [(488877,386005), (487853,384707), (486827,383405), (485799,382099), (484768,380788), (483736,379473), (482701,378153), (481664,376828), (480625,375499), (479584,374165)]
theorem evT0_1_4_ok : checkRange10 100000000 1900 2800 100 40 evT0_1_4 = some 0 := rfl
theorem evT1_1_4_ok : checkRange10 100000000 1900 2800 10 40 evT1_1_4 = some 1041312 := rfl
def evT0_1_5 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_1_5 : List (Nat × Nat) := [(478540,372827), (477494,371483), (476446,370135), (475395,368781), (474342,367423), (473287,366060), (472229,364691), (471169,363318), (470107,361939), (469042,360555)]
theorem evT0_1_5_ok : checkRange10 100000000 1900 2800 100 50 evT0_1_5 = some 0 := rfl
theorem evT1_1_5_ok : checkRange10 100000000 1900 2800 10 50 evT1_1_5 = some 1070839 := rfl
def evT0_1_6 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_1_6 : List (Nat × Nat) := [(467975,359165), (466905,357770), (465833,356370), (464759,354964), (463681,353553), (462602,352136), (461520,350713), (460435,349284), (459348,347850), (458258,346410)]
theorem evT0_1_6_ok : checkRange10 100000000 1900 2800 100 60 evT0_1_6 = some 0 := rfl
theorem evT1_1_6_ok : checkRange10 100000000 1900 2800 10 60 evT1_1_6 = some 1103101 := rfl
def evT0_1_7 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_1_7 : List (Nat × Nat) := [(457166,344963), (456071,343511), (454973,342052), (453873,340587), (452770,339116), (451664,337638), (450556,336154), (449445,334664), (448331,333166), (447214,331662)]
theorem evT0_1_7_ok : checkRange10 100000000 1900 2800 100 70 evT0_1_7 = some 0 := rfl
theorem evT1_1_7_ok : checkRange10 100000000 1900 2800 10 70 evT1_1_7 = some 1138550 := rfl
def evT0_1_8 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_1_8 : List (Nat × Nat) := [(446095,330151), (444972,328633), (443847,327108), (442719,325576), (441589,324037), (440455,322490), (439318,320936), (438179,319374), (437036,317804), (435890,316227)]
theorem evT0_1_8_ok : checkRange10 100000000 1900 2800 100 80 evT0_1_8 = some 0 := rfl
theorem evT1_1_8_ok : checkRange10 100000000 1900 2800 10 80 evT1_1_8 = some 1177764 := rfl
def evT0_1_9 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_1_9 : List (Nat × Nat) := [(434742,314642), (433590,313049), (432435,311448), (431278,309838), (430117,308220), (428953,306594), (427785,304959), (426615,303315), (425441,301662), (424265,300000)]
theorem evT0_1_9_ok : checkRange10 100000000 1900 2800 100 90 evT0_1_9 = some 0 := rfl
theorem evT1_1_9_ok : checkRange10 100000000 1900 2800 10 90 evT1_1_9 = some 1221494 := rfl
def evSumB1 : Dig9 := ⟨2002092,1734863,104467,104675,104885,105097,105309,105523,105738⟩
def odSumB1 : Dig9 := ⟨1069562,1092873,1117984,1145161,1174688,1206950,1242399,1281613,1325343⟩
theorem evMiss_1_eq : bandMiss evSumB1 odSumB1 = 0 := rfl
def evT0_2_1 : List (Nat × Nat) := [(509902,412310), (500000,400000), (489898,387298), (479584,374165), (469042,360555), (458258,346410), (447214,331662), (435890,316227), (424265,300000), (412311,282842)]
def evT1_2_1 : List (Nat × Nat) := [(599167,518652), (598332,517687), (597495,516720), (596658,515751), (595819,514781), (594979,513809), (594139,512835), (593296,511859), (592453,510881), (591608,509901)]
theorem evT0_2_1_ok : checkRange10 100000000 2800 3700 100 10 evT0_2_1 = some 1114895 := rfl
theorem evT1_2_1_ok : checkRange10 100000000 2800 3700 10 10 evT1_2_1 = some 811070 := rfl
def evT0_2_2 : List (Nat × Nat) := [(400000,264575), (387299,244948), (374166,223606), (360556,200000), (346411,173205), (331663,141421), (316228,100000), (300000,0), (300000,0), (282843,0)]
def evT1_2_2 : List (Nat × Nat) := [(590763,508920), (589916,507937), (589068,506951), (588218,505964), (587368,504975), (586516,503984), (585663,502991), (584808,501996), (583953,500999), (583096,500000)]
theorem evT0_2_2_ok : checkRange10 100000000 2800 3700 100 20 evT0_2_2 = some 2051411 := rfl
theorem evT1_2_2_ok : checkRange10 100000000 2800 3700 10 20 evT1_2_2 = some 824652 := rfl
def evT0_2_3 : List (Nat × Nat) := [(264576,0), (244949,0), (223607,0), (200000,0), (173206,0), (141422,0), (100000,0), (0,0), (0,0), (0,0)]
def evT1_2_3 : List (Nat × Nat) := [(582238,498998), (581378,497995), (580518,496990), (579656,495983), (578792,494974), (577928,493963), (577062,492950), (576195,491934), (575326,490917), (574457,489897)]
theorem evT0_2_3_ok : checkRange10 100000000 2800 3700 100 30 evT0_2_3 = some 1347760 := rfl
theorem evT1_2_3_ok : checkRange10 100000000 2800 3700 10 30 evT1_2_3 = some 838949 := rfl
def evT0_2_4 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_2_4 : List (Nat × Nat) := [(573586,488876), (572713,487852), (571840,486826), (570965,485798), (570088,484767), (569210,483735), (568331,482700), (567451,481663), (566569,480624), (565686,479583)]
theorem evT0_2_4_ok : checkRange10 100000000 2800 3700 100 40 evT0_2_4 = some 0 := rfl
theorem evT1_2_4_ok : checkRange10 100000000 2800 3700 10 40 evT1_2_4 = some 854015 := rfl
def evT0_2_5 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_2_5 : List (Nat × Nat) := [(564801,478539), (563915,477493), (563028,476445), (562139,475394), (561249,474341), (560358,473286), (559465,472228), (558570,471168), (557674,470106), (556777,469041)]
theorem evT0_2_5_ok : checkRange10 100000000 2800 3700 100 50 evT0_2_5 = some 0 := rfl
theorem evT1_2_5_ok : checkRange10 100000000 2800 3700 10 50 evT1_2_5 = some 869935 := rfl
def evT0_2_6 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_2_6 : List (Nat × Nat) := [(555878,467974), (554978,466904), (554076,465832), (553173,464758), (552269,463680), (551362,462601), (550455,461519), (549546,460434), (548635,459347), (547723,458257)]
theorem evT0_2_6_ok : checkRange10 100000000 2800 3700 100 60 evT0_2_6 = some 0 := rfl
theorem evT1_2_6_ok : checkRange10 100000000 2800 3700 10 60 evT1_2_6 = some 886789 := rfl
def evT0_2_7 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_2_7 : List (Nat × Nat) := [(546809,457165), (545894,456070), (544978,454972), (544059,453872), (543140,452769), (542218,451663), (541295,450555), (540371,449444), (539445,448330), (538517,447213)]
theorem evT0_2_7_ok : checkRange10 100000000 2800 3700 100 70 evT0_2_7 = some 0 := rfl
theorem evT1_2_7_ok : checkRange10 100000000 2800 3700 10 70 evT1_2_7 = some 904673 := rfl
def evT0_2_8 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_2_8 : List (Nat × Nat) := [(537588,446094), (536657,444971), (535724,443846), (534790,442718), (533854,441588), (532917,440454), (531978,439317), (531037,438178), (530095,437035), (529151,435889)]
theorem evT0_2_8_ok : checkRange10 100000000 2800 3700 100 80 evT0_2_8 = some 0 := rfl
theorem evT1_2_8_ok : checkRange10 100000000 2800 3700 10 80 evT1_2_8 = some 923701 := rfl
def evT0_2_9 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_2_9 : List (Nat × Nat) := [(528205,434741), (527258,433589), (526308,432434), (525358,431277), (524405,430116), (523451,428952), (522495,427784), (521537,426614), (520577,425440), (519616,424264)]
theorem evT0_2_9_ok : checkRange10 100000000 2800 3700 100 90 evT0_2_9 = some 0 := rfl
theorem evT1_2_9_ok : checkRange10 100000000 2800 3700 10 90 evT1_2_9 = some 943999 := rfl
def evSumB2 : Dig9 := ⟨1203075,2139716,1436189,88555,88681,88807,88935,89063,89191⟩
def odSumB2 : Dig9 := ⟨899126,912708,927005,942071,957991,974845,992729,1011757,1032055⟩
theorem evMiss_2_eq : bandMiss evSumB2 odSumB2 = 29773560 := rfl
def evT0_3_1 : List (Nat × Nat) := [(591608,509901), (583096,500000), (574457,489897), (565686,479583), (556777,469041), (547723,458257), (538517,447213), (529151,435889), (519616,424264), (509902,412310)]
def evT1_3_1 : List (Nat × Nat) := [(670075,599166), (669329,598331), (668581,597494), (667833,596657), (667084,595818), (666334,594978), (665583,594138), (664831,593295), (664079,592452), (663325,591607)]
theorem evT0_3_1_ok : checkRange10 100000000 3700 4600 100 10 evT0_3_1 = some 890178 := rfl
theorem evT1_3_1_ok : checkRange10 100000000 3700 4600 10 10 evT1_3_1 = some 713118 := rfl
def evT0_3_2 : List (Nat × Nat) := [(500000,400000), (489898,387298), (479584,374165), (469042,360555), (458258,346410), (447214,331662), (435890,316227), (424265,300000), (412311,282842), (400000,264575)]
def evT1_3_2 : List (Nat × Nat) := [(662571,590762), (661816,589915), (661060,589067), (660303,588217), (659546,587367), (658787,586515), (658028,585662), (657268,584807), (656506,583952), (655744,583095)]
theorem evT0_3_2_ok : checkRange10 100000000 3700 4600 100 20 evT0_3_2 = some 1152728 := rfl
theorem evT1_3_2_ok : checkRange10 100000000 3700 4600 10 20 evT1_3_2 = some 722270 := rfl
def evT0_3_3 : List (Nat × Nat) := [(387299,244948), (374166,223606), (360556,200000), (346411,173205), (331663,141421), (316228,100000), (300000,0), (300000,0), (282843,0), (264576,0)]
def evT1_3_3 : List (Nat × Nat) := [(654981,582237), (654218,581377), (653453,580517), (652687,579655), (651921,578791), (651153,577927), (650385,577061), (649616,576194), (648846,575325), (648075,574456)]
theorem evT0_3_3_ok : checkRange10 100000000 3700 4600 100 30 evT0_3_3 = some 2180562 := rfl
theorem evT1_3_3_ok : checkRange10 100000000 3700 4600 10 30 evT1_3_3 = some 731795 := rfl
def evT0_3_4 : List (Nat × Nat) := [(244949,0), (223607,0), (200000,0), (173206,0), (141422,0), (100000,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_3_4 : List (Nat × Nat) := [(647303,573585), (646530,572712), (645756,571839), (644981,570964), (644205,570087), (643429,569209), (642651,568330), (641873,567450), (641093,566568), (640313,565685)]
theorem evT0_3_4_ok : checkRange10 100000000 3700 4600 100 40 evT0_3_4 = some 1083184 := rfl
theorem evT1_3_4_ok : checkRange10 100000000 3700 4600 10 40 evT1_3_4 = some 741705 := rfl
def evT0_3_5 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_3_5 : List (Nat × Nat) := [(639532,564800), (638749,563914), (637966,563027), (637182,562138), (636397,561248), (635610,560357), (634823,559464), (634035,558569), (633246,557673), (632456,556776)]
theorem evT0_3_5_ok : checkRange10 100000000 3700 4600 100 50 evT0_3_5 = some 0 := rfl
theorem evT1_3_5_ok : checkRange10 100000000 3700 4600 10 50 evT1_3_5 = some 752030 := rfl
def evT0_3_6 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_3_6 : List (Nat × Nat) := [(631665,555877), (630873,554977), (630080,554075), (629286,553172), (628491,552268), (627695,551361), (626898,550454), (626100,549545), (625300,548634), (624500,547722)]
theorem evT0_3_6_ok : checkRange10 100000000 3700 4600 100 60 evT0_3_6 = some 0 := rfl
theorem evT1_3_6_ok : checkRange10 100000000 3700 4600 10 60 evT1_3_6 = some 762803 := rfl
def evT0_3_7 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_3_7 : List (Nat × Nat) := [(623699,546808), (622897,545893), (622094,544977), (621289,544058), (620484,543139), (619678,542217), (618870,541294), (618062,540370), (617252,539444), (616442,538516)]
theorem evT0_3_7_ok : checkRange10 100000000 3700 4600 100 70 evT0_3_7 = some 0 := rfl
theorem evT1_3_7_ok : checkRange10 100000000 3700 4600 10 70 evT1_3_7 = some 774051 := rfl
def evT0_3_8 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_3_8 : List (Nat × Nat) := [(615630,537587), (614818,536656), (614004,535723), (613189,534789), (612373,533853), (611556,532916), (610738,531977), (609919,531036), (609098,530094), (608277,529150)]
theorem evT0_3_8_ok : checkRange10 100000000 3700 4600 100 80 evT0_3_8 = some 0 := rfl
theorem evT1_3_8_ok : checkRange10 100000000 3700 4600 10 80 evT1_3_8 = some 785821 := rfl
def evT0_3_9 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_3_9 : List (Nat × Nat) := [(607454,528204), (606631,527257), (605806,526307), (604980,525357), (604153,524404), (603325,523450), (602495,522494), (601665,521536), (600833,520576), (600000,519615)]
theorem evT0_3_9_ok : checkRange10 100000000 3700 4600 100 90 evT0_3_9 = some 0 := rfl
theorem evT1_3_9_ok : checkRange10 100000000 3700 4600 10 90 evT1_3_9 = some 798142 := rfl
def evSumB3 : Dig9 := ⟨968089,1230725,2258645,1161353,78256,78343,78430,78518,78605⟩
def odSumB3 : Dig9 := ⟨790943,800095,809620,819530,829855,840628,851876,863646,875967⟩
theorem evMiss_3_eq : bandMiss evSumB3 odSumB3 = 75892000 := rfl
def evT0_4_1 : List (Nat × Nat) := [(663325,591607), (655744,583095), (648075,574456), (640313,565685), (632456,556776), (624500,547722), (616442,538516), (608277,529150), (600000,519615), (591608,509901)]
def evT1_4_1 : List (Nat × Nat) := [(734167,670074), (733485,669328), (732803,668580), (732121,667832), (731437,667083), (730754,666333), (730069,665582), (729384,664830), (728698,664078), (728011,663324)]
theorem evT0_4_1_ok : checkRange10 100000000 4600 5500 100 10 evT0_4_1 = some 764217 := rfl
theorem evT1_4_1_ok : checkRange10 100000000 4600 5500 10 10 evT1_4_1 = some 643885 := rfl
def evT0_4_2 : List (Nat × Nat) := [(583096,500000), (574457,489897), (565686,479583), (556777,469041), (547723,458257), (538517,447213), (529151,435889), (519616,424264), (509902,412310), (500000,400000)]
def evT1_4_2 : List (Nat × Nat) := [(727324,662570), (726637,661815), (725948,661059), (725259,660302), (724569,659545), (723879,658786), (723188,658027), (722496,657267), (721804,656505), (721111,655743)]
theorem evT0_4_2_ok : checkRange10 100000000 4600 5500 100 20 evT0_4_2 = some 908471 := rfl
theorem evT1_4_2_ok : checkRange10 100000000 4600 5500 10 20 evT1_4_2 = some 650596 := rfl
def evT0_4_3 : List (Nat × Nat) := [(489898,387298), (479584,374165), (469042,360555), (458258,346410), (447214,331662), (435890,316227), (424265,300000), (412311,282842), (400000,264575), (387299,244948)]
def evT1_4_3 : List (Nat × Nat) := [(720417,654980), (719723,654217), (719028,653452), (718332,652686), (717636,651920), (716938,651152), (716241,650384), (715542,649615), (714843,648845), (714143,648074)]
theorem evT0_4_3_ok : checkRange10 100000000 4600 5500 100 30 evT0_4_3 = some 1195079 := rfl
theorem evT1_4_3_ok : checkRange10 100000000 4600 5500 10 30 evT1_4_3 = some 657518 := rfl
def evT0_4_4 : List (Nat × Nat) := [(374166,223606), (360556,200000), (346411,173205), (331663,141421), (316228,100000), (300000,0), (300000,0), (282843,0), (264576,0), (244949,0)]
def evT1_4_4 : List (Nat × Nat) := [(713443,647302), (712742,646529), (712040,645755), (711337,644980), (710634,644204), (709930,643428), (709225,642650), (708520,641872), (707814,641092), (707107,640312)]
theorem evT0_4_4_ok : checkRange10 100000000 4600 5500 100 40 evT0_4_4 = some 2283160 := rfl
theorem evT1_4_4_ok : checkRange10 100000000 4600 5500 10 40 evT1_4_4 = some 664668 := rfl
def evT0_4_5 : List (Nat × Nat) := [(223607,0), (200000,0), (173206,0), (141422,0), (100000,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_4_5 : List (Nat × Nat) := [(706400,639531), (705692,638748), (704983,637965), (704273,637181), (703563,636396), (702852,635609), (702140,634822), (701428,634034), (700714,633245), (700000,632455)]
theorem evT0_4_5_ok : checkRange10 100000000 4600 5500 100 50 evT0_4_5 = some 838235 := rfl
theorem evT1_4_5_ok : checkRange10 100000000 4600 5500 10 50 evT1_4_5 = some 672059 := rfl
def evT0_4_6 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_4_6 : List (Nat × Nat) := [(699286,631664), (698570,630872), (697854,630079), (697138,629285), (696420,628490), (695702,627694), (694983,626897), (694263,626099), (693542,625299), (692821,624499)]
theorem evT0_4_6_ok : checkRange10 100000000 4600 5500 100 60 evT0_4_6 = some 0 := rfl
theorem evT1_4_6_ok : checkRange10 100000000 4600 5500 10 60 evT1_4_6 = some 679701 := rfl
def evT0_4_7 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_4_7 : List (Nat × Nat) := [(692099,623698), (691376,622896), (690652,622093), (689928,621288), (689203,620483), (688477,619677), (687750,618869), (687023,618061), (686295,617251), (685566,616441)]
theorem evT0_4_7_ok : checkRange10 100000000 4600 5500 100 70 evT0_4_7 = some 0 := rfl
theorem evT1_4_7_ok : checkRange10 100000000 4600 5500 10 70 evT1_4_7 = some 687612 := rfl
def evT0_4_8 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_4_8 : List (Nat × Nat) := [(684836,615629), (684106,614817), (683374,614003), (682642,613188), (681910,612372), (681176,611555), (680442,610737), (679706,609918), (678970,609097), (678233,608276)]
theorem evT0_4_8_ok : checkRange10 100000000 4600 5500 100 80 evT0_4_8 = some 0 := rfl
theorem evT1_4_8_ok : checkRange10 100000000 4600 5500 10 80 evT1_4_8 = some 695803 := rfl
def evT0_4_9 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_4_9 : List (Nat × Nat) := [(677496,607453), (676757,606630), (676018,605805), (675278,604979), (674537,604152), (673796,603324), (673053,602494), (672310,601664), (671566,600832), (670821,600000)]
theorem evT0_4_9_ok : checkRange10 100000000 4600 5500 100 90 evT0_4_9 = some 0 := rfl
theorem evT1_4_9_ok : checkRange10 100000000 4600 5500 10 90 evT1_4_9 = some 704299 := rfl
def evSumB4 : Dig9 := ⟨834783,979100,1265772,2353917,909055,70885,70949,71014,71078⟩
def odSumB4 : Dig9 := ⟨714386,721097,728019,735169,742560,750202,758113,766304,774800⟩
theorem evMiss_4_eq : bandMiss evSumB4 odSumB4 = 115467500 := rfl
def evT0_5_1 : List (Nat × Nat) := [(728011,663324), (721111,655743), (714143,648074), (707107,640312), (700000,632455), (692821,624499), (685566,616441), (678233,608276), (670821,600000), (663325,591607)]
def evT1_5_1 : List (Nat × Nat) := [(793096,734166), (792465,733484), (791834,732802), (791202,732120), (790570,731436), (789937,730753), (789304,730068), (788670,729383), (788036,728697), (787401,728010)]
theorem evT0_5_1_ok : checkRange10 100000000 5500 6400 100 10 evT0_5_1 = some 680407 := rfl
theorem evT1_5_1_ok : checkRange10 100000000 5500 6400 10 10 evT1_5_1 = some 591596 := rfl
def evT0_5_2 : List (Nat × Nat) := [(655744,583095), (648075,574456), (640313,565685), (632456,556776), (624500,547722), (616442,538516), (608277,529150), (600000,519615), (591608,509901), (583096,500000)]
def evT1_5_2 : List (Nat × Nat) := [(786766,727323), (786130,726636), (785494,725947), (784857,725258), (784220,724568), (783582,723878), (782944,723187), (782305,722495), (781665,721803), (781025,721110)]
theorem evT0_5_2_ok : checkRange10 100000000 5500 6400 100 20 evT0_5_2 = some 775595 := rfl
theorem evT1_5_2_ok : checkRange10 100000000 5500 6400 10 20 evT1_5_2 = some 596783 := rfl
def evT0_5_3 : List (Nat × Nat) := [(574457,489897), (565686,479583), (556777,469041), (547723,458257), (538517,447213), (529151,435889), (519616,424264), (509902,412310), (500000,400000), (489898,387298)]
def evT1_5_3 : List (Nat × Nat) := [(780385,720416), (779744,719722), (779103,719027), (778461,718331), (777818,717635), (777175,716937), (776531,716240), (775887,715541), (775242,714842), (774597,714142)]
theorem evT0_5_3_ok : checkRange10 100000000 5500 6400 100 30 evT0_5_3 = some 927975 := rfl
theorem evT1_5_3_ok : checkRange10 100000000 5500 6400 10 30 evT1_5_3 = some 602110 := rfl
def evT0_5_4 : List (Nat × Nat) := [(479584,374165), (469042,360555), (458258,346410), (447214,331662), (435890,316227), (424265,300000), (412311,282842), (400000,264575), (387299,244948), (374166,223606)]
def evT1_5_4 : List (Nat × Nat) := [(773951,713442), (773305,712741), (772658,712039), (772011,711336), (771363,710633), (770714,709929), (770065,709224), (769416,708519), (768766,707813), (768115,707106)]
theorem evT0_5_4_ok : checkRange10 100000000 5500 6400 100 40 evT0_5_4 = some 1243039 := rfl
theorem evT1_5_4_ok : checkRange10 100000000 5500 6400 10 40 evT1_5_4 = some 607582 := rfl
def evT0_5_5 : List (Nat × Nat) := [(360556,200000), (346411,173205), (331663,141421), (316228,100000), (300000,0), (300000,0), (282843,0), (264576,0), (244949,0), (223607,0)]
def evT1_5_5 : List (Nat × Nat) := [(767464,706399), (766812,705691), (766160,704982), (765507,704272), (764853,703562), (764199,702851), (763545,702139), (762890,701427), (762234,700713), (761578,700000)]
theorem evT0_5_5_ok : checkRange10 100000000 5500 6400 100 50 evT0_5_5 = some 2356207 := rfl
theorem evT1_5_5_ok : checkRange10 100000000 5500 6400 10 50 evT1_5_5 = some 613206 := rfl
def evT0_5_6 : List (Nat × Nat) := [(200000,0), (173206,0), (141422,0), (100000,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_5_6 : List (Nat × Nat) := [(760921,699285), (760264,698569), (759606,697853), (758947,697137), (758288,696419), (757628,695701), (756968,694982), (756307,694262), (755646,693541), (754984,692820)]
theorem evT0_5_6_ok : checkRange10 100000000 5500 6400 100 60 evT0_5_6 = some 614628 := rfl
theorem evT1_5_6_ok : checkRange10 100000000 5500 6400 10 60 evT1_5_6 = some 618990 := rfl
def evT0_5_7 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_5_7 : List (Nat × Nat) := [(754321,692098), (753658,691375), (752995,690651), (752330,689927), (751665,689202), (751000,688476), (750334,687749), (749667,687022), (749000,686294), (748332,685565)]
theorem evT0_5_7_ok : checkRange10 100000000 5500 6400 100 70 evT0_5_7 = some 0 := rfl
theorem evT1_5_7_ok : checkRange10 100000000 5500 6400 10 70 evT1_5_7 = some 624943 := rfl
def evT0_5_8 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_5_8 : List (Nat × Nat) := [(747664,684835), (746994,684105), (746325,683373), (745655,682641), (744984,681909), (744312,681175), (743640,680441), (742968,679705), (742294,678969), (741620,678232)]
theorem evT0_5_8_ok : checkRange10 100000000 5500 6400 100 80 evT0_5_8 = some 0 := rfl
theorem evT1_5_8_ok : checkRange10 100000000 5500 6400 10 80 evT1_5_8 = some 631071 := rfl
def evT0_5_9 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_5_9 : List (Nat × Nat) := [(740946,677495), (740271,676756), (739595,676017), (738919,675277), (738242,674536), (737564,673795), (736886,673052), (736207,672309), (735528,671565), (734847,670820)]
theorem evT0_5_9_ok : checkRange10 100000000 5500 6400 100 90 evT0_5_9 = some 0 := rfl
theorem evT1_5_9_ok : checkRange10 100000000 5500 6400 10 90 evT1_5_9 = some 637383 := rfl
def evSumB5 : Dig9 := ⟨745380,840617,993047,1308160,2421379,679849,65272,65322,65373⟩
def odSumB5 : Dig9 := ⟨656519,661706,667033,672505,678129,683913,689866,695994,702306⟩
theorem evMiss_5_eq : bandMiss evSumB5 odSumB5 = 144601450 := rfl
def evT0_6_1 : List (Nat × Nat) := [(787401,728010), (781025,721110), (774597,714142), (768115,707106), (761578,700000), (754984,692820), (748332,685565), (741620,678232), (734847,670820), (728011,663324)]
def evT1_6_1 : List (Nat × Nat) := [(847939,793095), (847349,792464), (846759,791833), (846168,791201), (845577,790569), (844986,789936), (844394,789303), (843801,788669), (843209,788035), (842615,787400)]
theorem evT0_6_1_ok : checkRange10 100000000 6400 7300 100 10 evT0_6_1 = some 619381 := rfl
theorem evT1_6_1_ok : checkRange10 100000000 6400 7300 10 10 evT1_6_1 = some 550292 := rfl
def evT0_6_2 : List (Nat × Nat) := [(721111,655743), (714143,648074), (707107,640312), (700000,632455), (692821,624499), (685566,616441), (678233,608276), (670821,600000), (663325,591607), (655744,583095)]
def evT1_6_2 : List (Nat × Nat) := [(842022,786765), (841428,786129), (840833,785493), (840239,784856), (839643,784219), (839048,783581), (838451,782943), (837855,782304), (837258,781664), (836661,781024)]
theorem evT0_6_2_ok : checkRange10 100000000 6400 7300 100 20 evT0_6_2 = some 688369 := rfl
theorem evT1_6_2_ok : checkRange10 100000000 6400 7300 10 20 evT1_6_2 = some 554460 := rfl
def evT0_6_3 : List (Nat × Nat) := [(648075,574456), (640313,565685), (632456,556776), (624500,547722), (616442,538516), (608277,529150), (600000,519615), (591608,509901), (583096,500000), (574457,489897)]
def evT1_6_3 : List (Nat × Nat) := [(836063,780384), (835464,779743), (834866,779102), (834267,778460), (833667,777817), (833067,777174), (832467,776530), (831866,775886), (831265,775241), (830663,774596)]
theorem evT0_6_3_ok : checkRange10 100000000 6400 7300 100 30 evT0_6_3 = some 787506 := rfl
theorem evT1_6_3_ok : checkRange10 100000000 6400 7300 10 30 evT1_6_3 = some 558722 := rfl
def evT0_6_4 : List (Nat × Nat) := [(565686,479583), (556777,469041), (547723,458257), (538517,447213), (529151,435889), (519616,424264), (509902,412310), (500000,400000), (489898,387298), (479584,374165)]
def evT1_6_4 : List (Nat × Nat) := [(830061,773950), (829458,773304), (828855,772657), (828252,772010), (827648,771362), (827043,770713), (826439,770064), (825833,769415), (825228,768765), (824622,768114)]
theorem evT0_6_4_ok : checkRange10 100000000 6400 7300 100 40 evT0_6_4 = some 948834 := rfl
theorem evT1_6_4_ok : checkRange10 100000000 6400 7300 10 40 evT1_6_4 = some 563085 := rfl
def evT0_6_5 : List (Nat × Nat) := [(469042,360555), (458258,346410), (447214,331662), (435890,316227), (424265,300000), (412311,282842), (400000,264575), (387299,244948), (374166,223606), (360556,200000)]
def evT1_6_5 : List (Nat × Nat) := [(824015,767463), (823408,766811), (822801,766159), (822193,765506), (821584,764852), (820976,764198), (820366,763544), (819757,762889), (819146,762233), (818536,761577)]
theorem evT0_6_5_ok : checkRange10 100000000 6400 7300 100 50 evT0_6_5 = some 1298176 := rfl
theorem evT1_6_5_ok : checkRange10 100000000 6400 7300 10 50 evT1_6_5 = some 567550 := rfl
def evT0_6_6 : List (Nat × Nat) := [(346411,173205), (331663,141421), (316228,100000), (300000,0), (300000,0), (282843,0), (264576,0), (244949,0), (223607,0), (200000,0)]
def evT1_6_6 : List (Nat × Nat) := [(817925,760920), (817313,760263), (816701,759605), (816089,758946), (815476,758287), (814862,757627), (814249,756967), (813634,756306), (813020,755645), (812404,754983)]
theorem evT0_6_6_ok : checkRange10 100000000 6400 7300 100 60 evT0_6_6 = some 2395651 := rfl
theorem evT1_6_6_ok : checkRange10 100000000 6400 7300 10 60 evT1_6_6 = some 572124 := rfl
def evT0_6_7 : List (Nat × Nat) := [(173206,0), (141422,0), (100000,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_6_7 : List (Nat × Nat) := [(811789,754320), (811172,753657), (810556,752994), (809939,752329), (809321,751664), (808703,750999), (808085,750333), (807466,749666), (806846,748999), (806226,748331)]
theorem evT0_6_7_ok : checkRange10 100000000 6400 7300 100 70 evT0_6_7 = some 414628 := rfl
theorem evT1_6_7_ok : checkRange10 100000000 6400 7300 10 70 evT1_6_7 = some 576811 := rfl
def evT0_6_8 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_6_8 : List (Nat × Nat) := [(805606,747663), (804985,746993), (804364,746324), (803742,745654), (803119,744983), (802497,744311), (801873,743639), (801250,742967), (800625,742293), (800000,741619)]
theorem evT0_6_8_ok : checkRange10 100000000 6400 7300 100 80 evT0_6_8 = some 0 := rfl
theorem evT1_6_8_ok : checkRange10 100000000 6400 7300 10 80 evT1_6_8 = some 581615 := rfl
def evT0_6_9 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_6_9 : List (Nat × Nat) := [(799375,740945), (798750,740270), (798123,739594), (797497,738918), (796869,738241), (796242,737563), (795613,736885), (794985,736206), (794356,735527), (793726,734846)]
theorem evT0_6_9_ok : checkRange10 100000000 6400 7300 100 90 evT0_6_9 = some 0 := rfl
theorem evT1_6_9_ok : checkRange10 100000000 6400 7300 10 90 evT1_6_9 = some 586541 := rfl
def evSumB6 : Dig9 := ⟨679912,748940,848117,1009486,1358867,2456384,475400,60813,60854⟩
def odSumB6 : Dig9 := ⟨610782,614950,619212,623575,628040,632614,637301,642105,647031⟩
theorem evMiss_6_eq : bandMiss evSumB6 odSumB6 = 167219500 := rfl
def evT0_7_1 : List (Nat × Nat) := [(842615,787400), (836661,781024), (830663,774596), (824622,768114), (818536,761577), (812404,754983), (806226,748331), (800000,741619), (793726,734846), (787401,728010)]
def evT1_7_1 : List (Nat × Nat) := [(899445,847938), (898889,847348), (898332,846758), (897776,846167), (897218,845576), (896661,844985), (896103,844393), (895545,843800), (894987,843208), (894428,842614)]
theorem evT0_7_1_ok : checkRange10 100000000 7300 8200 100 10 evT0_7_1 = some 572354 := rfl
theorem evT1_7_1_ok : checkRange10 100000000 7300 8200 10 10 evT1_7_1 = some 516597 := rfl
def evT0_7_2 : List (Nat × Nat) := [(781025,721110), (774597,714142), (768115,707106), (761578,700000), (754984,692820), (748332,685565), (741620,678232), (734847,670820), (728011,663324), (721111,655743)]
def evT1_7_2 : List (Nat × Nat) := [(893868,842021), (893309,841427), (892749,840832), (892189,840238), (891628,839642), (891067,839047), (890506,838450), (889944,837854), (889382,837257), (888820,836660)]
theorem evT0_7_2_ok : checkRange10 100000000 7300 8200 100 20 evT0_7_2 = some 625358 := rfl
theorem evT1_7_2_ok : checkRange10 100000000 7300 8200 10 20 evT1_7_2 = some 520034 := rfl
def evT0_7_3 : List (Nat × Nat) := [(714143,648074), (707107,640312), (700000,632455), (692821,624499), (685566,616441), (678233,608276), (670821,600000), (663325,591607), (655744,583095), (648075,574456)]
def evT1_7_3 : List (Nat × Nat) := [(888257,836062), (887694,835463), (887131,834865), (886567,834266), (886003,833666), (885438,833066), (884873,832466), (884308,831865), (883743,831264), (883177,830662)]
theorem evT0_7_3_ok : checkRange10 100000000 7300 8200 100 30 evT0_7_3 = some 696620 := rfl
theorem evT1_7_3_ok : checkRange10 100000000 7300 8200 10 30 evT1_7_3 = some 523546 := rfl
def evT0_7_4 : List (Nat × Nat) := [(640313,565685), (632456,556776), (624500,547722), (616442,538516), (608277,529150), (600000,519615), (591608,509901), (583096,500000), (574457,489897), (565686,479583)]
def evT1_7_4 : List (Nat × Nat) := [(882610,830060), (882044,829457), (881477,828854), (880909,828251), (880341,827647), (879773,827042), (879205,826438), (878636,825832), (878067,825227), (877497,824621)]
theorem evT0_7_4_ok : checkRange10 100000000 7300 8200 100 40 evT0_7_4 = some 799990 := rfl
theorem evT1_7_4_ok : checkRange10 100000000 7300 8200 10 40 evT1_7_4 = some 527130 := rfl
def evT0_7_5 : List (Nat × Nat) := [(556777,469041), (547723,458257), (538517,447213), (529151,435889), (519616,424264), (509902,412310), (500000,400000), (489898,387298), (479584,374165), (469042,360555)]
def evT1_7_5 : List (Nat × Nat) := [(876927,824014), (876357,823407), (875786,822800), (875215,822192), (874643,821583), (874071,820975), (873499,820365), (872927,819756), (872354,819145), (871780,818535)]
theorem evT0_7_5_ok : checkRange10 100000000 7300 8200 100 50 evT0_7_5 = some 971218 := rfl
theorem evT1_7_5_ok : checkRange10 100000000 7300 8200 10 50 evT1_7_5 = some 530787 := rfl
def evT0_7_6 : List (Nat × Nat) := [(458258,346410), (447214,331662), (435890,316227), (424265,300000), (412311,282842), (400000,264575), (387299,244948), (374166,223606), (360556,200000), (346411,173205)]
def evT1_7_6 : List (Nat × Nat) := [(871207,817924), (870632,817312), (870058,816700), (869483,816088), (868908,815475), (868332,814861), (867756,814248), (867180,813633), (866603,813019), (866026,812403)]
theorem evT0_7_6_ok : checkRange10 100000000 7300 8200 100 60 evT0_7_6 = some 1362895 := rfl
theorem evT1_7_6_ok : checkRange10 100000000 7300 8200 10 60 evT1_7_6 = some 534522 := rfl
def evT0_7_7 : List (Nat × Nat) := [(331663,141421), (316228,100000), (300000,0), (300000,0), (282843,0), (264576,0), (244949,0), (223607,0), (200000,0), (173206,0)]
def evT1_7_7 : List (Nat × Nat) := [(865448,811788), (864870,811171), (864292,810555), (863713,809938), (863134,809320), (862555,808702), (861975,808084), (861395,807465), (860814,806845), (860233,806225)]
theorem evT0_7_7_ok : checkRange10 100000000 7300 8200 100 70 evT0_7_7 = some 2395651 := rfl
theorem evT1_7_7_ok : checkRange10 100000000 7300 8200 10 70 evT1_7_7 = some 538336 := rfl
def evT0_7_8 : List (Nat × Nat) := [(141422,0), (100000,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_7_8 : List (Nat × Nat) := [(859652,805605), (859070,804984), (858488,804363), (857905,803741), (857322,803118), (856738,802496), (856155,801872), (855570,801249), (854986,800624), (854401,800000)]
theorem evT0_7_8_ok : checkRange10 100000000 7300 8200 100 80 evT0_7_8 = some 241422 := rfl
theorem evT1_7_8_ok : checkRange10 100000000 7300 8200 10 80 evT1_7_8 = some 542235 := rfl
def evT0_7_9 : List (Nat × Nat) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_7_9 : List (Nat × Nat) := [(853815,799374), (853230,798749), (852643,798122), (852057,797496), (851470,796868), (850882,796241), (850295,795612), (849706,794984), (849118,794355), (848529,793725)]
theorem evT0_7_9_ok : checkRange10 100000000 7300 8200 100 90 evT0_7_9 = some 0 := rfl
theorem evT1_7_9_ok : checkRange10 100000000 7300 8200 10 90 evT1_7_9 = some 546219 := rfl
def evSumB7 : Dig9 := ⟨629246,682284,753579,856982,1028244,1419954,2452744,298548,57159⟩
def odSumB7 : Dig9 := ⟨573455,576892,580404,583988,587645,591380,595194,599093,603077⟩
theorem evMiss_7_eq : bandMiss evSumB7 odSumB7 = 185443600 := rfl
def evT0_8_1 : List (Nat × Nat) := [(894428,842614), (888820,836660), (883177,830662), (877497,824621), (871780,818535), (866026,812403), (860233,806225), (854401,800000), (848529,793725), (842615,787400)]
def evT1_8_1 : List (Nat × Nat) := [(948157,899444), (947629,898888), (947101,898331), (946573,897775), (946045,897217), (945516,896660), (944987,896102), (944458,895544), (943928,894986), (943399,894427)]
theorem evT0_8_1_ok : checkRange10 100000000 8200 9100 100 10 evT0_8_1 = some 534661 := rfl
theorem evT1_8_1_ok : checkRange10 100000000 8200 9100 10 10 evT1_8_1 = some 488419 := rfl
def evT0_8_2 : List (Nat × Nat) := [(836661,781024), (830663,774596), (824622,768114), (818536,761577), (812404,754983), (806226,748331), (800000,741619), (793726,734846), (787401,728010), (781025,721110)]
def evT1_8_2 : List (Nat × Nat) := [(942868,893867), (942338,893308), (941807,892748), (941276,892188), (940745,891627), (940213,891066), (939681,890505), (939149,889943), (938617,889381), (938084,888819)]
theorem evT0_8_2_ok : checkRange10 100000000 8200 9100 100 20 evT0_8_2 = some 577054 := rfl
theorem evT1_8_2_ok : checkRange10 100000000 8200 9100 10 20 evT1_8_2 = some 491326 := rfl
def evT0_8_3 : List (Nat × Nat) := [(774597,714142), (768115,707106), (761578,700000), (754984,692820), (748332,685565), (741620,678232), (734847,670820), (728011,663324), (721111,655743), (714143,648074)]
def evT1_8_3 : List (Nat × Nat) := [(937550,888256), (937017,887693), (936483,887130), (935949,886566), (935415,886002), (934880,885437), (934345,884872), (933810,884307), (933274,883742), (932738,883176)]
theorem evT0_8_3_ok : checkRange10 100000000 8200 9100 100 30 evT0_8_3 = some 631512 := rfl
theorem evT1_8_3_ok : checkRange10 100000000 8200 9100 10 30 evT1_8_3 = some 494280 := rfl
def evT0_8_4 : List (Nat × Nat) := [(707107,640312), (700000,632455), (692821,624499), (685566,616441), (678233,608276), (670821,600000), (663325,591607), (655744,583095), (648075,574456), (640313,565685)]
def evT1_8_4 : List (Nat × Nat) := [(932202,882609), (931666,882043), (931129,881476), (930592,880908), (930054,880340), (929517,879772), (928978,879204), (928440,878635), (927901,878066), (927362,877496)]
theorem evT0_8_4_ok : checkRange10 100000000 8200 9100 100 40 evT0_8_4 = some 705179 := rfl
theorem evT1_8_4_ok : checkRange10 100000000 8200 9100 10 40 evT1_8_4 = some 497292 := rfl
def evT0_8_5 : List (Nat × Nat) := [(632456,556776), (624500,547722), (616442,538516), (608277,529150), (600000,519615), (591608,509901), (583096,500000), (574457,489897), (565686,479583), (556777,469041)]
def evT1_8_5 : List (Nat × Nat) := [(926823,876926), (926283,876356), (925743,875785), (925203,875214), (924663,874642), (924122,874070), (923580,873498), (923039,872926), (922497,872353), (921955,871779)]
theorem evT0_8_5_ok : checkRange10 100000000 8200 9100 100 50 evT0_8_5 = some 813098 := rfl
theorem evT1_8_5_ok : checkRange10 100000000 8200 9100 10 50 evT1_8_5 = some 500359 := rfl
def evT0_8_6 : List (Nat × Nat) := [(547723,458257), (538517,447213), (529151,435889), (519616,424264), (509902,412310), (500000,400000), (489898,387298), (479584,374165), (469042,360555), (458258,346410)]
def evT1_8_6 : List (Nat × Nat) := [(921412,871206), (920870,870631), (920327,870057), (919783,869482), (919239,868907), (918695,868331), (918151,867755), (917606,867179), (917061,866602), (916516,866025)]
theorem evT0_8_6_ok : checkRange10 100000000 8200 9100 100 60 evT0_8_6 = some 995330 := rfl
theorem evT1_8_6_ok : checkRange10 100000000 8200 9100 10 60 evT1_8_6 = some 503485 := rfl
def evT0_8_7 : List (Nat × Nat) := [(447214,331662), (435890,316227), (424265,300000), (412311,282842), (400000,264575), (387299,244948), (374166,223606), (360556,200000), (346411,173205), (331663,141421)]
def evT1_8_7 : List (Nat × Nat) := [(915970,865447), (915424,864869), (914878,864291), (914331,863712), (913784,863133), (913237,862554), (912689,861974), (912141,861394), (911593,860813), (911044,860232)]
theorem evT0_8_7_ok : checkRange10 100000000 8200 9100 100 70 evT0_8_7 = some 1441289 := rfl
theorem evT1_8_7_ok : checkRange10 100000000 8200 9100 10 70 evT1_8_7 = some 506672 := rfl
def evT0_8_8 : List (Nat × Nat) := [(316228,100000), (300000,0), (300000,0), (282843,0), (264576,0), (244949,0), (223607,0), (200000,0), (173206,0), (141422,0)]
def evT1_8_8 : List (Nat × Nat) := [(910495,859651), (909946,859069), (909396,858487), (908846,857904), (908296,857321), (907745,856737), (907194,856154), (906643,855569), (906091,854985), (905539,854400)]
theorem evT0_8_8_ok : checkRange10 100000000 8200 9100 100 80 evT0_8_8 = some 2346831 := rfl
theorem evT1_8_8_ok : checkRange10 100000000 8200 9100 10 80 evT1_8_8 = some 509914 := rfl
def evT0_8_9 : List (Nat × Nat) := [(100000,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
def evT1_8_9 : List (Nat × Nat) := [(904987,853814), (904434,853229), (903881,852642), (903328,852056), (902774,851469), (902220,850881), (901666,850294), (901111,849705), (900556,849117), (900000,848528)]
theorem evT0_8_9_ok : checkRange10 100000000 8200 9100 100 90 evT0_8_9 = some 100000 := rfl
theorem evT1_8_9_ok : checkRange10 100000000 8200 9100 10 90 evT1_8_9 = some 513222 := rfl
def evSumB8 : Dig9 := ⟨588500,630921,685407,759102,867050,1049310,1495297,2400868,154065⟩
def odSumB8 : Dig9 := ⟨542229,545136,548090,551102,554169,557295,560482,563724,567032⟩
theorem evMiss_8_eq : bandMiss evSumB8 odSumB8 = 200537050 := rfl
def evT0_9_1 : List (Nat × Nat) := [(943399,894427), (938084,888819), (932738,883176), (927362,877496), (921955,871779), (916516,866025), (911044,860232), (905539,854400), (900000,848528), (894428,842614)]
def evT1_9_1 : List (Nat × Nat) := [(994485,948156), (993982,947628), (993479,947100), (992976,946572), (992472,946044), (991968,945515), (991464,944986), (990960,944457), (990455,943927), (989950,943398)]
theorem evT0_9_1_ok : checkRange10 100000000 9100 10000 100 10 evT0_9_1 = some 503569 := rfl
theorem evT1_9_1_ok : checkRange10 100000000 9100 10000 10 10 evT1_9_1 = some 464408 := rfl
def evT0_9_2 : List (Nat × Nat) := [(888820,836660), (883177,830662), (877497,824621), (871780,818535), (866026,812403), (860233,806225), (854401,800000), (848529,793725), (842615,787400), (836661,781024)]
def evT1_9_2 : List (Nat × Nat) := [(989445,942867), (988939,942337), (988434,941806), (987928,941275), (987421,940744), (986915,940212), (986408,939680), (985901,939148), (985394,938616), (984886,938083)]
theorem evT0_9_2_ok : checkRange10 100000000 9100 10000 100 20 evT0_9_2 = some 538484 := rfl
theorem evT1_9_2_ok : checkRange10 100000000 9100 10000 10 20 evT1_9_2 = some 466903 := rfl
def evT0_9_3 : List (Nat × Nat) := [(830663,774596), (824622,768114), (818536,761577), (812404,754983), (806226,748331), (800000,741619), (793726,734846), (787401,728010), (781025,721110), (774597,714142)]
def evT1_9_3 : List (Nat × Nat) := [(984378,937549), (983870,937016), (983362,936482), (982853,935948), (982345,935414), (981836,934879), (981326,934344), (980816,933809), (980307,933273), (979796,932737)]
theorem evT0_9_3_ok : checkRange10 100000000 9100 10000 100 30 evT0_9_3 = some 581872 := rfl
theorem evT1_9_3_ok : checkRange10 100000000 9100 10000 10 30 evT1_9_3 = some 469438 := rfl
def evT0_9_4 : List (Nat × Nat) := [(768115,707106), (761578,700000), (754984,692820), (748332,685565), (741620,678232), (734847,670820), (728011,663324), (721111,655743), (714143,648074), (707107,640312)]
def evT1_9_4 : List (Nat × Nat) := [(979286,932201), (978775,931665), (978264,931128), (977753,930591), (977242,930053), (976730,929516), (976218,928977), (975705,928439), (975193,927900), (974680,927361)]
theorem evT0_9_4_ok : checkRange10 100000000 9100 10000 100 40 evT0_9_4 = some 637852 := rfl
theorem evT1_9_4_ok : checkRange10 100000000 9100 10000 10 40 evT1_9_4 = some 472015 := rfl
def evT0_9_5 : List (Nat × Nat) := [(700000,632455), (692821,624499), (685566,616441), (678233,608276), (670821,600000), (663325,591607), (655744,583095), (648075,574456), (640313,565685), (632456,556776)]
def evT1_9_5 : List (Nat × Nat) := [(974167,926822), (973653,926282), (973140,925742), (972626,925202), (972112,924662), (971597,924121), (971082,923579), (970567,923038), (970052,922496), (969536,921954)]
theorem evT0_9_5_ok : checkRange10 100000000 9100 10000 100 50 evT0_9_5 = some 714064 := rfl
theorem evT1_9_5_ok : checkRange10 100000000 9100 10000 10 50 evT1_9_5 = some 474634 := rfl
def evT0_9_6 : List (Nat × Nat) := [(624500,547722), (616442,538516), (608277,529150), (600000,519615), (591608,509901), (583096,500000), (574457,489897), (565686,479583), (556777,469041), (547723,458257)]
def evT1_9_6 : List (Nat × Nat) := [(969021,921411), (968505,920869), (967988,920326), (967471,919782), (966954,919238), (966437,918694), (965920,918150), (965402,917605), (964884,917060), (964366,916515)]
theorem evT0_9_6_ok : checkRange10 100000000 9100 10000 100 60 evT0_9_6 = some 826884 := rfl
theorem evT1_9_6_ok : checkRange10 100000000 9100 10000 10 60 evT1_9_6 = some 477298 := rfl
def evT0_9_7 : List (Nat × Nat) := [(538517,447213), (529151,435889), (519616,424264), (509902,412310), (500000,400000), (489898,387298), (479584,374165), (469042,360555), (458258,346410), (447214,331662)]
def evT1_9_7 : List (Nat × Nat) := [(963847,915969), (963328,915423), (962809,914877), (962289,914330), (961770,913783), (961250,913236), (960729,912688), (960209,912140), (959688,911592), (959167,911043)]
theorem evT0_9_7_ok : checkRange10 100000000 9100 10000 100 70 evT0_9_7 = some 1021416 := rfl
theorem evT1_9_7_ok : checkRange10 100000000 9100 10000 10 70 evT1_9_7 = some 480005 := rfl
def evT0_9_8 : List (Nat × Nat) := [(435890,316227), (424265,300000), (412311,282842), (400000,264575), (387299,244948), (374166,223606), (360556,200000), (346411,173205), (331663,141421), (316228,100000)]
def evT1_9_8 : List (Nat × Nat) := [(958645,910494), (958124,909945), (957602,909395), (957079,908845), (956557,908295), (956034,907744), (955511,907193), (954987,906642), (954464,906090), (953940,905538)]
theorem evT0_9_8_ok : checkRange10 100000000 9100 10000 100 80 evT0_9_8 = some 1541965 := rfl
theorem evT1_9_8_ok : checkRange10 100000000 9100 10000 10 80 evT1_9_8 = some 482762 := rfl
def evT0_9_9 : List (Nat × Nat) := [(300000,0), (300000,0), (282843,0), (264576,0), (244949,0), (223607,0), (200000,0), (173206,0), (141422,0), (100000,0)]
def evT1_9_9 : List (Nat × Nat) := [(953415,904986), (952891,904433), (952366,903880), (951841,903327), (951315,902773), (950790,902219), (950264,901665), (949737,901110), (949211,900555), (948684,900000)]
theorem evT0_9_9_ok : checkRange10 100000000 9100 10000 100 90 evT0_9_9 = some 2230603 := rfl
theorem evT1_9_9_ok : checkRange10 100000000 9100 10000 10 90 evT1_9_9 = some 485566 := rfl
def evSumB9 : Dig9 := ⟨554801,589740,633152,689157,765393,878237,1072794,1593367,2282030⟩
def odSumB9 : Dig9 := ⟨515615,518110,520645,523222,525841,528505,531212,533969,536773⟩
theorem evMiss_9_eq : bandMiss evSumB9 odSumB9 = 213305400 := rfl

def evenEvSumNat : Nat → Dig9
  | 0 => evSumB0 | 1 => evSumB1 | 2 => evSumB2 | 3 => evSumB3 | 4 => evSumB4
  | 5 => evSumB5 | 6 => evSumB6 | 7 => evSumB7 | 8 => evSumB8 | _ => evSumB9

def evenOdSumNat : Nat → Dig9
  | 0 => odSumB0 | 1 => odSumB1 | 2 => odSumB2 | 3 => odSumB3 | 4 => odSumB4
  | 5 => odSumB5 | 6 => odSumB6 | 7 => odSumB7 | 8 => odSumB8 | _ => odSumB9

def evenEvSum (b : Fin 10) : Dig9 := evenEvSumNat b.1
def evenOdSum (b : Fin 10) : Dig9 := evenOdSumNat b.1

def evenReWitNat : Nat → Nat × Nat
  | 0 => (48305, 34960)
  | 1 => (58690, 48304)
  | 2 => (67495, 58689)
  | 3 => (75278, 67494)
  | 4 => (82328, 75277)
  | 5 => (88820, 82327)
  | 6 => (94869, 88819)
  | 7 => (100555, 94868)
  | 8 => (105935, 100554)
  | 9 => (111056, 105934)
  | _ => (0, 0)
def evenReWit (b : Fin 10) : Nat × Nat := evenReWitNat b.1

def evenRoWitNat : Nat → Nat × Nat
  | 0 => (483046, 349602)
  | 1 => (586894, 483045)
  | 2 => (674949, 586893)
  | 3 => (752773, 674948)
  | 4 => (823273, 752772)
  | 5 => (888195, 823272)
  | 6 => (948684, 888194)
  | 7 => (1005541, 948683)
  | 8 => (1059350, 1005540)
  | 9 => (1110556, 1059349)
  | _ => (0, 0)
def evenRoWit (b : Fin 10) : Nat × Nat := evenRoWitNat b.1

def evenT2WitB0 : Nat → Nat × Nat
  | 1 => (433590, 313049) | 2 => (432435, 311448) | 3 => (431278, 309838) | 4 => (430117, 308220) | 5 => (428953, 306594) | 6 => (427785, 304959) | 7 => (426615, 303315) | 8 => (425441, 301662) | 9 => (424265, 300000) | _ => (0, 0)
def evenT2WitB1 : Nat → Nat × Nat
  | 1 => (527258, 433589) | 2 => (526308, 432434) | 3 => (525358, 431277) | 4 => (524405, 430116) | 5 => (523451, 428952) | 6 => (522495, 427784) | 7 => (521537, 426614) | 8 => (520577, 425440) | 9 => (519616, 424264) | _ => (0, 0)
def evenT2WitB2 : Nat → Nat × Nat
  | 1 => (606631, 527257) | 2 => (605806, 526307) | 3 => (604980, 525357) | 4 => (604153, 524404) | 5 => (603325, 523450) | 6 => (602495, 522494) | 7 => (601665, 521536) | 8 => (600833, 520576) | 9 => (600000, 519615) | _ => (0, 0)
def evenT2WitB3 : Nat → Nat × Nat
  | 1 => (676757, 606630) | 2 => (676018, 605805) | 3 => (675278, 604979) | 4 => (674537, 604152) | 5 => (673796, 603324) | 6 => (673053, 602494) | 7 => (672310, 601664) | 8 => (671566, 600832) | 9 => (670821, 600000) | _ => (0, 0)
def evenT2WitB4 : Nat → Nat × Nat
  | 1 => (740271, 676756) | 2 => (739595, 676017) | 3 => (738919, 675277) | 4 => (738242, 674536) | 5 => (737564, 673795) | 6 => (736886, 673052) | 7 => (736207, 672309) | 8 => (735528, 671565) | 9 => (734847, 670820) | _ => (0, 0)
def evenT2WitB5 : Nat → Nat × Nat
  | 1 => (798750, 740270) | 2 => (798123, 739594) | 3 => (797497, 738918) | 4 => (796869, 738241) | 5 => (796242, 737563) | 6 => (795613, 736885) | 7 => (794985, 736206) | 8 => (794356, 735527) | 9 => (793726, 734846) | _ => (0, 0)
def evenT2WitB6 : Nat → Nat × Nat
  | 1 => (853230, 798749) | 2 => (852643, 798122) | 3 => (852057, 797496) | 4 => (851470, 796868) | 5 => (850882, 796241) | 6 => (850295, 795612) | 7 => (849706, 794984) | 8 => (849118, 794355) | 9 => (848529, 793725) | _ => (0, 0)
def evenT2WitB7 : Nat → Nat × Nat
  | 1 => (904434, 853229) | 2 => (903881, 852642) | 3 => (903328, 852056) | 4 => (902774, 851469) | 5 => (902220, 850881) | 6 => (901666, 850294) | 7 => (901111, 849705) | 8 => (900556, 849117) | 9 => (900000, 848528) | _ => (0, 0)
def evenT2WitB8 : Nat → Nat × Nat
  | 1 => (952891, 904433) | 2 => (952366, 903880) | 3 => (951841, 903327) | 4 => (951315, 902773) | 5 => (950790, 902219) | 6 => (950264, 901665) | 7 => (949737, 901110) | 8 => (949211, 900555) | 9 => (948684, 900000) | _ => (0, 0)
def evenT2WitB9 : Nat → Nat × Nat
  | 1 => (999000, 952890) | 2 => (998499, 952365) | 3 => (997998, 951840) | 4 => (997497, 951314) | 5 => (996996, 950789) | 6 => (996494, 950263) | 7 => (995992, 949736) | 8 => (995490, 949210) | 9 => (994988, 948683) | _ => (0, 0)
def evenT2WitNat : Nat → Nat → Nat × Nat
  | 0 => evenT2WitB0 | 1 => evenT2WitB1 | 2 => evenT2WitB2 | 3 => evenT2WitB3 | 4 => evenT2WitB4 | 5 => evenT2WitB5 | 6 => evenT2WitB6 | 7 => evenT2WitB7 | 8 => evenT2WitB8 | 9 => evenT2WitB9 | _ => fun _ => (0, 0)
def evenT2Wit (b : Fin 10) (s : Nat) : Nat × Nat := evenT2WitNat b.1 s

def evenT0WitsB0 : Nat → List (Nat × Nat)
  | 1 => evT0_0_1 | 2 => evT0_0_2 | 3 => evT0_0_3 | 4 => evT0_0_4 | 5 => evT0_0_5 | 6 => evT0_0_6 | 7 => evT0_0_7 | 8 => evT0_0_8 | 9 => evT0_0_9 | _ => []
def evenT0WitsB1 : Nat → List (Nat × Nat)
  | 1 => evT0_1_1 | 2 => evT0_1_2 | 3 => evT0_1_3 | 4 => evT0_1_4 | 5 => evT0_1_5 | 6 => evT0_1_6 | 7 => evT0_1_7 | 8 => evT0_1_8 | 9 => evT0_1_9 | _ => []
def evenT0WitsB2 : Nat → List (Nat × Nat)
  | 1 => evT0_2_1 | 2 => evT0_2_2 | 3 => evT0_2_3 | 4 => evT0_2_4 | 5 => evT0_2_5 | 6 => evT0_2_6 | 7 => evT0_2_7 | 8 => evT0_2_8 | 9 => evT0_2_9 | _ => []
def evenT0WitsB3 : Nat → List (Nat × Nat)
  | 1 => evT0_3_1 | 2 => evT0_3_2 | 3 => evT0_3_3 | 4 => evT0_3_4 | 5 => evT0_3_5 | 6 => evT0_3_6 | 7 => evT0_3_7 | 8 => evT0_3_8 | 9 => evT0_3_9 | _ => []
def evenT0WitsB4 : Nat → List (Nat × Nat)
  | 1 => evT0_4_1 | 2 => evT0_4_2 | 3 => evT0_4_3 | 4 => evT0_4_4 | 5 => evT0_4_5 | 6 => evT0_4_6 | 7 => evT0_4_7 | 8 => evT0_4_8 | 9 => evT0_4_9 | _ => []
def evenT0WitsB5 : Nat → List (Nat × Nat)
  | 1 => evT0_5_1 | 2 => evT0_5_2 | 3 => evT0_5_3 | 4 => evT0_5_4 | 5 => evT0_5_5 | 6 => evT0_5_6 | 7 => evT0_5_7 | 8 => evT0_5_8 | 9 => evT0_5_9 | _ => []
def evenT0WitsB6 : Nat → List (Nat × Nat)
  | 1 => evT0_6_1 | 2 => evT0_6_2 | 3 => evT0_6_3 | 4 => evT0_6_4 | 5 => evT0_6_5 | 6 => evT0_6_6 | 7 => evT0_6_7 | 8 => evT0_6_8 | 9 => evT0_6_9 | _ => []
def evenT0WitsB7 : Nat → List (Nat × Nat)
  | 1 => evT0_7_1 | 2 => evT0_7_2 | 3 => evT0_7_3 | 4 => evT0_7_4 | 5 => evT0_7_5 | 6 => evT0_7_6 | 7 => evT0_7_7 | 8 => evT0_7_8 | 9 => evT0_7_9 | _ => []
def evenT0WitsB8 : Nat → List (Nat × Nat)
  | 1 => evT0_8_1 | 2 => evT0_8_2 | 3 => evT0_8_3 | 4 => evT0_8_4 | 5 => evT0_8_5 | 6 => evT0_8_6 | 7 => evT0_8_7 | 8 => evT0_8_8 | 9 => evT0_8_9 | _ => []
def evenT0WitsB9 : Nat → List (Nat × Nat)
  | 1 => evT0_9_1 | 2 => evT0_9_2 | 3 => evT0_9_3 | 4 => evT0_9_4 | 5 => evT0_9_5 | 6 => evT0_9_6 | 7 => evT0_9_7 | 8 => evT0_9_8 | 9 => evT0_9_9 | _ => []
def evenT0WitsNat : Nat → Nat → List (Nat × Nat)
  | 0 => evenT0WitsB0 | 1 => evenT0WitsB1 | 2 => evenT0WitsB2 | 3 => evenT0WitsB3 | 4 => evenT0WitsB4 | 5 => evenT0WitsB5 | 6 => evenT0WitsB6 | 7 => evenT0WitsB7 | 8 => evenT0WitsB8 | 9 => evenT0WitsB9 | _ => fun _ => []
def evenT0Wits (b : Fin 10) (s : Nat) : List (Nat × Nat) := evenT0WitsNat b.1 s

def evenT1WitsB0 : Nat → List (Nat × Nat)
  | 1 => evT1_0_1 | 2 => evT1_0_2 | 3 => evT1_0_3 | 4 => evT1_0_4 | 5 => evT1_0_5 | 6 => evT1_0_6 | 7 => evT1_0_7 | 8 => evT1_0_8 | 9 => evT1_0_9 | _ => []
def evenT1WitsB1 : Nat → List (Nat × Nat)
  | 1 => evT1_1_1 | 2 => evT1_1_2 | 3 => evT1_1_3 | 4 => evT1_1_4 | 5 => evT1_1_5 | 6 => evT1_1_6 | 7 => evT1_1_7 | 8 => evT1_1_8 | 9 => evT1_1_9 | _ => []
def evenT1WitsB2 : Nat → List (Nat × Nat)
  | 1 => evT1_2_1 | 2 => evT1_2_2 | 3 => evT1_2_3 | 4 => evT1_2_4 | 5 => evT1_2_5 | 6 => evT1_2_6 | 7 => evT1_2_7 | 8 => evT1_2_8 | 9 => evT1_2_9 | _ => []
def evenT1WitsB3 : Nat → List (Nat × Nat)
  | 1 => evT1_3_1 | 2 => evT1_3_2 | 3 => evT1_3_3 | 4 => evT1_3_4 | 5 => evT1_3_5 | 6 => evT1_3_6 | 7 => evT1_3_7 | 8 => evT1_3_8 | 9 => evT1_3_9 | _ => []
def evenT1WitsB4 : Nat → List (Nat × Nat)
  | 1 => evT1_4_1 | 2 => evT1_4_2 | 3 => evT1_4_3 | 4 => evT1_4_4 | 5 => evT1_4_5 | 6 => evT1_4_6 | 7 => evT1_4_7 | 8 => evT1_4_8 | 9 => evT1_4_9 | _ => []
def evenT1WitsB5 : Nat → List (Nat × Nat)
  | 1 => evT1_5_1 | 2 => evT1_5_2 | 3 => evT1_5_3 | 4 => evT1_5_4 | 5 => evT1_5_5 | 6 => evT1_5_6 | 7 => evT1_5_7 | 8 => evT1_5_8 | 9 => evT1_5_9 | _ => []
def evenT1WitsB6 : Nat → List (Nat × Nat)
  | 1 => evT1_6_1 | 2 => evT1_6_2 | 3 => evT1_6_3 | 4 => evT1_6_4 | 5 => evT1_6_5 | 6 => evT1_6_6 | 7 => evT1_6_7 | 8 => evT1_6_8 | 9 => evT1_6_9 | _ => []
def evenT1WitsB7 : Nat → List (Nat × Nat)
  | 1 => evT1_7_1 | 2 => evT1_7_2 | 3 => evT1_7_3 | 4 => evT1_7_4 | 5 => evT1_7_5 | 6 => evT1_7_6 | 7 => evT1_7_7 | 8 => evT1_7_8 | 9 => evT1_7_9 | _ => []
def evenT1WitsB8 : Nat → List (Nat × Nat)
  | 1 => evT1_8_1 | 2 => evT1_8_2 | 3 => evT1_8_3 | 4 => evT1_8_4 | 5 => evT1_8_5 | 6 => evT1_8_6 | 7 => evT1_8_7 | 8 => evT1_8_8 | 9 => evT1_8_9 | _ => []
def evenT1WitsB9 : Nat → List (Nat × Nat)
  | 1 => evT1_9_1 | 2 => evT1_9_2 | 3 => evT1_9_3 | 4 => evT1_9_4 | 5 => evT1_9_5 | 6 => evT1_9_6 | 7 => evT1_9_7 | 8 => evT1_9_8 | 9 => evT1_9_9 | _ => []
def evenT1WitsNat : Nat → Nat → List (Nat × Nat)
  | 0 => evenT1WitsB0 | 1 => evenT1WitsB1 | 2 => evenT1WitsB2 | 3 => evenT1WitsB3 | 4 => evenT1WitsB4 | 5 => evenT1WitsB5 | 6 => evenT1WitsB6 | 7 => evenT1WitsB7 | 8 => evenT1WitsB8 | 9 => evenT1WitsB9 | _ => fun _ => []
def evenT1Wits (b : Fin 10) (s : Nat) : List (Nat × Nat) := evenT1WitsNat b.1 s

theorem even_total_miss :
    ∑ b : Fin 10, bandMiss (evenEvSum b) (evenOdSum b) = 1132240060 := by
  have h : ∑ b : Fin 10, bandMiss (evenEvSum b) (evenOdSum b) =
      ∑ i ∈ Finset.range 10, bandMiss (evenEvSumNat i) (evenOdSumNat i) :=
    (Finset.sum_range (fun i => bandMiss (evenEvSumNat i) (evenOdSumNat i))).symm
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    evenEvSumNat, evenOdSumNat,
    evMiss_0_eq, evMiss_1_eq, evMiss_2_eq, evMiss_3_eq, evMiss_4_eq,
    evMiss_5_eq, evMiss_6_eq, evMiss_7_eq, evMiss_8_eq, evMiss_9_eq]

theorem evRe_0_ok : validWit 100000000 81 1000 1900 0 10 48305 34960 = true := rfl
theorem evRe_1_ok : validWit 100000000 81 1900 2800 0 10 58690 48304 = true := rfl
theorem evRe_2_ok : validWit 100000000 81 2800 3700 0 10 67495 58689 = true := rfl
theorem evRe_3_ok : validWit 100000000 81 3700 4600 0 10 75278 67494 = true := rfl
theorem evRe_4_ok : validWit 100000000 81 4600 5500 0 10 82328 75277 = true := rfl
theorem evRe_5_ok : validWit 100000000 81 5500 6400 0 10 88820 82327 = true := rfl
theorem evRe_6_ok : validWit 100000000 81 6400 7300 0 10 94869 88819 = true := rfl
theorem evRe_7_ok : validWit 100000000 81 7300 8200 0 10 100555 94868 = true := rfl
theorem evRe_8_ok : validWit 100000000 81 8200 9100 0 10 105935 100554 = true := rfl
theorem evRe_9_ok : validWit 100000000 81 9100 10000 0 10 111056 105934 = true := rfl

theorem evRo_0_ok : validWit 10000000000 81 1000 1900 0 10 483046 349602 = true := rfl
theorem evRo_1_ok : validWit 10000000000 81 1900 2800 0 10 586894 483045 = true := rfl
theorem evRo_2_ok : validWit 10000000000 81 2800 3700 0 10 674949 586893 = true := rfl
theorem evRo_3_ok : validWit 10000000000 81 3700 4600 0 10 752773 674948 = true := rfl
theorem evRo_4_ok : validWit 10000000000 81 4600 5500 0 10 823273 752772 = true := rfl
theorem evRo_5_ok : validWit 10000000000 81 5500 6400 0 10 888195 823272 = true := rfl
theorem evRo_6_ok : validWit 10000000000 81 6400 7300 0 10 948684 888194 = true := rfl
theorem evRo_7_ok : validWit 10000000000 81 7300 8200 0 10 1005541 948683 = true := rfl
theorem evRo_8_ok : validWit 10000000000 81 8200 9100 0 10 1059350 1005540 = true := rfl
theorem evRo_9_ok : validWit 10000000000 81 9100 10000 0 10 1110556 1059349 = true := rfl

theorem evT2_0_1_ok : validWit 100000000 1 1000 1900 10 20 433590 313049 = true := rfl
theorem evT2_0_2_ok : validWit 100000000 1 1000 1900 20 30 432435 311448 = true := rfl
theorem evT2_0_3_ok : validWit 100000000 1 1000 1900 30 40 431278 309838 = true := rfl
theorem evT2_0_4_ok : validWit 100000000 1 1000 1900 40 50 430117 308220 = true := rfl
theorem evT2_0_5_ok : validWit 100000000 1 1000 1900 50 60 428953 306594 = true := rfl
theorem evT2_0_6_ok : validWit 100000000 1 1000 1900 60 70 427785 304959 = true := rfl
theorem evT2_0_7_ok : validWit 100000000 1 1000 1900 70 80 426615 303315 = true := rfl
theorem evT2_0_8_ok : validWit 100000000 1 1000 1900 80 90 425441 301662 = true := rfl
theorem evT2_0_9_ok : validWit 100000000 1 1000 1900 90 100 424265 300000 = true := rfl
theorem evT2_1_1_ok : validWit 100000000 1 1900 2800 10 20 527258 433589 = true := rfl
theorem evT2_1_2_ok : validWit 100000000 1 1900 2800 20 30 526308 432434 = true := rfl
theorem evT2_1_3_ok : validWit 100000000 1 1900 2800 30 40 525358 431277 = true := rfl
theorem evT2_1_4_ok : validWit 100000000 1 1900 2800 40 50 524405 430116 = true := rfl
theorem evT2_1_5_ok : validWit 100000000 1 1900 2800 50 60 523451 428952 = true := rfl
theorem evT2_1_6_ok : validWit 100000000 1 1900 2800 60 70 522495 427784 = true := rfl
theorem evT2_1_7_ok : validWit 100000000 1 1900 2800 70 80 521537 426614 = true := rfl
theorem evT2_1_8_ok : validWit 100000000 1 1900 2800 80 90 520577 425440 = true := rfl
theorem evT2_1_9_ok : validWit 100000000 1 1900 2800 90 100 519616 424264 = true := rfl
theorem evT2_2_1_ok : validWit 100000000 1 2800 3700 10 20 606631 527257 = true := rfl
theorem evT2_2_2_ok : validWit 100000000 1 2800 3700 20 30 605806 526307 = true := rfl
theorem evT2_2_3_ok : validWit 100000000 1 2800 3700 30 40 604980 525357 = true := rfl
theorem evT2_2_4_ok : validWit 100000000 1 2800 3700 40 50 604153 524404 = true := rfl
theorem evT2_2_5_ok : validWit 100000000 1 2800 3700 50 60 603325 523450 = true := rfl
theorem evT2_2_6_ok : validWit 100000000 1 2800 3700 60 70 602495 522494 = true := rfl
theorem evT2_2_7_ok : validWit 100000000 1 2800 3700 70 80 601665 521536 = true := rfl
theorem evT2_2_8_ok : validWit 100000000 1 2800 3700 80 90 600833 520576 = true := rfl
theorem evT2_2_9_ok : validWit 100000000 1 2800 3700 90 100 600000 519615 = true := rfl
theorem evT2_3_1_ok : validWit 100000000 1 3700 4600 10 20 676757 606630 = true := rfl
theorem evT2_3_2_ok : validWit 100000000 1 3700 4600 20 30 676018 605805 = true := rfl
theorem evT2_3_3_ok : validWit 100000000 1 3700 4600 30 40 675278 604979 = true := rfl
theorem evT2_3_4_ok : validWit 100000000 1 3700 4600 40 50 674537 604152 = true := rfl
theorem evT2_3_5_ok : validWit 100000000 1 3700 4600 50 60 673796 603324 = true := rfl
theorem evT2_3_6_ok : validWit 100000000 1 3700 4600 60 70 673053 602494 = true := rfl
theorem evT2_3_7_ok : validWit 100000000 1 3700 4600 70 80 672310 601664 = true := rfl
theorem evT2_3_8_ok : validWit 100000000 1 3700 4600 80 90 671566 600832 = true := rfl
theorem evT2_3_9_ok : validWit 100000000 1 3700 4600 90 100 670821 600000 = true := rfl
theorem evT2_4_1_ok : validWit 100000000 1 4600 5500 10 20 740271 676756 = true := rfl
theorem evT2_4_2_ok : validWit 100000000 1 4600 5500 20 30 739595 676017 = true := rfl
theorem evT2_4_3_ok : validWit 100000000 1 4600 5500 30 40 738919 675277 = true := rfl
theorem evT2_4_4_ok : validWit 100000000 1 4600 5500 40 50 738242 674536 = true := rfl
theorem evT2_4_5_ok : validWit 100000000 1 4600 5500 50 60 737564 673795 = true := rfl
theorem evT2_4_6_ok : validWit 100000000 1 4600 5500 60 70 736886 673052 = true := rfl
theorem evT2_4_7_ok : validWit 100000000 1 4600 5500 70 80 736207 672309 = true := rfl
theorem evT2_4_8_ok : validWit 100000000 1 4600 5500 80 90 735528 671565 = true := rfl
theorem evT2_4_9_ok : validWit 100000000 1 4600 5500 90 100 734847 670820 = true := rfl
theorem evT2_5_1_ok : validWit 100000000 1 5500 6400 10 20 798750 740270 = true := rfl
theorem evT2_5_2_ok : validWit 100000000 1 5500 6400 20 30 798123 739594 = true := rfl
theorem evT2_5_3_ok : validWit 100000000 1 5500 6400 30 40 797497 738918 = true := rfl
theorem evT2_5_4_ok : validWit 100000000 1 5500 6400 40 50 796869 738241 = true := rfl
theorem evT2_5_5_ok : validWit 100000000 1 5500 6400 50 60 796242 737563 = true := rfl
theorem evT2_5_6_ok : validWit 100000000 1 5500 6400 60 70 795613 736885 = true := rfl
theorem evT2_5_7_ok : validWit 100000000 1 5500 6400 70 80 794985 736206 = true := rfl
theorem evT2_5_8_ok : validWit 100000000 1 5500 6400 80 90 794356 735527 = true := rfl
theorem evT2_5_9_ok : validWit 100000000 1 5500 6400 90 100 793726 734846 = true := rfl
theorem evT2_6_1_ok : validWit 100000000 1 6400 7300 10 20 853230 798749 = true := rfl
theorem evT2_6_2_ok : validWit 100000000 1 6400 7300 20 30 852643 798122 = true := rfl
theorem evT2_6_3_ok : validWit 100000000 1 6400 7300 30 40 852057 797496 = true := rfl
theorem evT2_6_4_ok : validWit 100000000 1 6400 7300 40 50 851470 796868 = true := rfl
theorem evT2_6_5_ok : validWit 100000000 1 6400 7300 50 60 850882 796241 = true := rfl
theorem evT2_6_6_ok : validWit 100000000 1 6400 7300 60 70 850295 795612 = true := rfl
theorem evT2_6_7_ok : validWit 100000000 1 6400 7300 70 80 849706 794984 = true := rfl
theorem evT2_6_8_ok : validWit 100000000 1 6400 7300 80 90 849118 794355 = true := rfl
theorem evT2_6_9_ok : validWit 100000000 1 6400 7300 90 100 848529 793725 = true := rfl
theorem evT2_7_1_ok : validWit 100000000 1 7300 8200 10 20 904434 853229 = true := rfl
theorem evT2_7_2_ok : validWit 100000000 1 7300 8200 20 30 903881 852642 = true := rfl
theorem evT2_7_3_ok : validWit 100000000 1 7300 8200 30 40 903328 852056 = true := rfl
theorem evT2_7_4_ok : validWit 100000000 1 7300 8200 40 50 902774 851469 = true := rfl
theorem evT2_7_5_ok : validWit 100000000 1 7300 8200 50 60 902220 850881 = true := rfl
theorem evT2_7_6_ok : validWit 100000000 1 7300 8200 60 70 901666 850294 = true := rfl
theorem evT2_7_7_ok : validWit 100000000 1 7300 8200 70 80 901111 849705 = true := rfl
theorem evT2_7_8_ok : validWit 100000000 1 7300 8200 80 90 900556 849117 = true := rfl
theorem evT2_7_9_ok : validWit 100000000 1 7300 8200 90 100 900000 848528 = true := rfl
theorem evT2_8_1_ok : validWit 100000000 1 8200 9100 10 20 952891 904433 = true := rfl
theorem evT2_8_2_ok : validWit 100000000 1 8200 9100 20 30 952366 903880 = true := rfl
theorem evT2_8_3_ok : validWit 100000000 1 8200 9100 30 40 951841 903327 = true := rfl
theorem evT2_8_4_ok : validWit 100000000 1 8200 9100 40 50 951315 902773 = true := rfl
theorem evT2_8_5_ok : validWit 100000000 1 8200 9100 50 60 950790 902219 = true := rfl
theorem evT2_8_6_ok : validWit 100000000 1 8200 9100 60 70 950264 901665 = true := rfl
theorem evT2_8_7_ok : validWit 100000000 1 8200 9100 70 80 949737 901110 = true := rfl
theorem evT2_8_8_ok : validWit 100000000 1 8200 9100 80 90 949211 900555 = true := rfl
theorem evT2_8_9_ok : validWit 100000000 1 8200 9100 90 100 948684 900000 = true := rfl
theorem evT2_9_1_ok : validWit 100000000 1 9100 10000 10 20 999000 952890 = true := rfl
theorem evT2_9_2_ok : validWit 100000000 1 9100 10000 20 30 998499 952365 = true := rfl
theorem evT2_9_3_ok : validWit 100000000 1 9100 10000 30 40 997998 951840 = true := rfl
theorem evT2_9_4_ok : validWit 100000000 1 9100 10000 40 50 997497 951314 = true := rfl
theorem evT2_9_5_ok : validWit 100000000 1 9100 10000 50 60 996996 950789 = true := rfl
theorem evT2_9_6_ok : validWit 100000000 1 9100 10000 60 70 996494 950263 = true := rfl
theorem evT2_9_7_ok : validWit 100000000 1 9100 10000 70 80 995992 949736 = true := rfl
theorem evT2_9_8_ok : validWit 100000000 1 9100 10000 80 90 995490 949210 = true := rfl
theorem evT2_9_9_ok : validWit 100000000 1 9100 10000 90 100 994988 948683 = true := rfl

theorem even_re_valid_0 (hb : 0 < 10) :
    validWit 100000000 81 (1000 + 900 * 0) (1000 + 900 * (0 + 1)) 0 10
      (evenReWit ⟨0, hb⟩).1 (evenReWit ⟨0, hb⟩).2 = true := by
  apply validWit_eq_of_eq evRe_0_ok <;> rfl

theorem even_re_valid_1 (hb : 1 < 10) :
    validWit 100000000 81 (1000 + 900 * 1) (1000 + 900 * (1 + 1)) 0 10
      (evenReWit ⟨1, hb⟩).1 (evenReWit ⟨1, hb⟩).2 = true := by
  apply validWit_eq_of_eq evRe_1_ok <;> rfl

theorem even_re_valid_2 (hb : 2 < 10) :
    validWit 100000000 81 (1000 + 900 * 2) (1000 + 900 * (2 + 1)) 0 10
      (evenReWit ⟨2, hb⟩).1 (evenReWit ⟨2, hb⟩).2 = true := by
  apply validWit_eq_of_eq evRe_2_ok <;> rfl

theorem even_re_valid_3 (hb : 3 < 10) :
    validWit 100000000 81 (1000 + 900 * 3) (1000 + 900 * (3 + 1)) 0 10
      (evenReWit ⟨3, hb⟩).1 (evenReWit ⟨3, hb⟩).2 = true := by
  apply validWit_eq_of_eq evRe_3_ok <;> rfl

theorem even_re_valid_4 (hb : 4 < 10) :
    validWit 100000000 81 (1000 + 900 * 4) (1000 + 900 * (4 + 1)) 0 10
      (evenReWit ⟨4, hb⟩).1 (evenReWit ⟨4, hb⟩).2 = true := by
  apply validWit_eq_of_eq evRe_4_ok <;> rfl

theorem even_re_valid_5 (hb : 5 < 10) :
    validWit 100000000 81 (1000 + 900 * 5) (1000 + 900 * (5 + 1)) 0 10
      (evenReWit ⟨5, hb⟩).1 (evenReWit ⟨5, hb⟩).2 = true := by
  apply validWit_eq_of_eq evRe_5_ok <;> rfl

theorem even_re_valid_6 (hb : 6 < 10) :
    validWit 100000000 81 (1000 + 900 * 6) (1000 + 900 * (6 + 1)) 0 10
      (evenReWit ⟨6, hb⟩).1 (evenReWit ⟨6, hb⟩).2 = true := by
  apply validWit_eq_of_eq evRe_6_ok <;> rfl

theorem even_re_valid_7 (hb : 7 < 10) :
    validWit 100000000 81 (1000 + 900 * 7) (1000 + 900 * (7 + 1)) 0 10
      (evenReWit ⟨7, hb⟩).1 (evenReWit ⟨7, hb⟩).2 = true := by
  apply validWit_eq_of_eq evRe_7_ok <;> rfl

theorem even_re_valid_8 (hb : 8 < 10) :
    validWit 100000000 81 (1000 + 900 * 8) (1000 + 900 * (8 + 1)) 0 10
      (evenReWit ⟨8, hb⟩).1 (evenReWit ⟨8, hb⟩).2 = true := by
  apply validWit_eq_of_eq evRe_8_ok <;> rfl

theorem even_re_valid_9 (hb : 9 < 10) :
    validWit 100000000 81 (1000 + 900 * 9) (1000 + 900 * (9 + 1)) 0 10
      (evenReWit ⟨9, hb⟩).1 (evenReWit ⟨9, hb⟩).2 = true := by
  apply validWit_eq_of_eq evRe_9_ok <;> rfl

theorem even_re_valid : ∀ (b : Fin 10),
    validWit 100000000 81 (1000 + 900 * b.1) (1000 + 900 * (b.1 + 1)) 0 10
      (evenReWit b).1 (evenReWit b).2 = true
  | ⟨0, h⟩ => even_re_valid_0 h
  | ⟨1, h⟩ => even_re_valid_1 h
  | ⟨2, h⟩ => even_re_valid_2 h
  | ⟨3, h⟩ => even_re_valid_3 h
  | ⟨4, h⟩ => even_re_valid_4 h
  | ⟨5, h⟩ => even_re_valid_5 h
  | ⟨6, h⟩ => even_re_valid_6 h
  | ⟨7, h⟩ => even_re_valid_7 h
  | ⟨8, h⟩ => even_re_valid_8 h
  | ⟨9, h⟩ => even_re_valid_9 h
  | ⟨n + 10, h⟩ => by omega

theorem even_ro_valid_0 (hb : 0 < 10) :
    validWit 10000000000 81 (1000 + 900 * 0) (1000 + 900 * (0 + 1)) 0 10
      (evenRoWit ⟨0, hb⟩).1 (evenRoWit ⟨0, hb⟩).2 = true := by
  apply validWit_eq_of_eq evRo_0_ok <;> rfl

theorem even_ro_valid_1 (hb : 1 < 10) :
    validWit 10000000000 81 (1000 + 900 * 1) (1000 + 900 * (1 + 1)) 0 10
      (evenRoWit ⟨1, hb⟩).1 (evenRoWit ⟨1, hb⟩).2 = true := by
  apply validWit_eq_of_eq evRo_1_ok <;> rfl

theorem even_ro_valid_2 (hb : 2 < 10) :
    validWit 10000000000 81 (1000 + 900 * 2) (1000 + 900 * (2 + 1)) 0 10
      (evenRoWit ⟨2, hb⟩).1 (evenRoWit ⟨2, hb⟩).2 = true := by
  apply validWit_eq_of_eq evRo_2_ok <;> rfl

theorem even_ro_valid_3 (hb : 3 < 10) :
    validWit 10000000000 81 (1000 + 900 * 3) (1000 + 900 * (3 + 1)) 0 10
      (evenRoWit ⟨3, hb⟩).1 (evenRoWit ⟨3, hb⟩).2 = true := by
  apply validWit_eq_of_eq evRo_3_ok <;> rfl

theorem even_ro_valid_4 (hb : 4 < 10) :
    validWit 10000000000 81 (1000 + 900 * 4) (1000 + 900 * (4 + 1)) 0 10
      (evenRoWit ⟨4, hb⟩).1 (evenRoWit ⟨4, hb⟩).2 = true := by
  apply validWit_eq_of_eq evRo_4_ok <;> rfl

theorem even_ro_valid_5 (hb : 5 < 10) :
    validWit 10000000000 81 (1000 + 900 * 5) (1000 + 900 * (5 + 1)) 0 10
      (evenRoWit ⟨5, hb⟩).1 (evenRoWit ⟨5, hb⟩).2 = true := by
  apply validWit_eq_of_eq evRo_5_ok <;> rfl

theorem even_ro_valid_6 (hb : 6 < 10) :
    validWit 10000000000 81 (1000 + 900 * 6) (1000 + 900 * (6 + 1)) 0 10
      (evenRoWit ⟨6, hb⟩).1 (evenRoWit ⟨6, hb⟩).2 = true := by
  apply validWit_eq_of_eq evRo_6_ok <;> rfl

theorem even_ro_valid_7 (hb : 7 < 10) :
    validWit 10000000000 81 (1000 + 900 * 7) (1000 + 900 * (7 + 1)) 0 10
      (evenRoWit ⟨7, hb⟩).1 (evenRoWit ⟨7, hb⟩).2 = true := by
  apply validWit_eq_of_eq evRo_7_ok <;> rfl

theorem even_ro_valid_8 (hb : 8 < 10) :
    validWit 10000000000 81 (1000 + 900 * 8) (1000 + 900 * (8 + 1)) 0 10
      (evenRoWit ⟨8, hb⟩).1 (evenRoWit ⟨8, hb⟩).2 = true := by
  apply validWit_eq_of_eq evRo_8_ok <;> rfl

theorem even_ro_valid_9 (hb : 9 < 10) :
    validWit 10000000000 81 (1000 + 900 * 9) (1000 + 900 * (9 + 1)) 0 10
      (evenRoWit ⟨9, hb⟩).1 (evenRoWit ⟨9, hb⟩).2 = true := by
  apply validWit_eq_of_eq evRo_9_ok <;> rfl

theorem even_ro_valid : ∀ (b : Fin 10),
    validWit 10000000000 81 (1000 + 900 * b.1) (1000 + 900 * (b.1 + 1)) 0 10
      (evenRoWit b).1 (evenRoWit b).2 = true
  | ⟨0, h⟩ => even_ro_valid_0 h
  | ⟨1, h⟩ => even_ro_valid_1 h
  | ⟨2, h⟩ => even_ro_valid_2 h
  | ⟨3, h⟩ => even_ro_valid_3 h
  | ⟨4, h⟩ => even_ro_valid_4 h
  | ⟨5, h⟩ => even_ro_valid_5 h
  | ⟨6, h⟩ => even_ro_valid_6 h
  | ⟨7, h⟩ => even_ro_valid_7 h
  | ⟨8, h⟩ => even_ro_valid_8 h
  | ⟨9, h⟩ => even_ro_valid_9 h
  | ⟨n + 10, h⟩ => by omega

theorem even_t2_valid_0 (hb : 0 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    validWit 100000000 1 (1000 + 900 * 0) (1000 + 900 * (0 + 1)) (10 * s) (10 * (s + 1))
      (evenT2Wit ⟨0, hb⟩ s).1 (evenT2Wit ⟨0, hb⟩ s).2 = true
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply validWit_eq_of_eq evT2_0_1_ok <;> rfl
  | 2, _, _ => by apply validWit_eq_of_eq evT2_0_2_ok <;> rfl
  | 3, _, _ => by apply validWit_eq_of_eq evT2_0_3_ok <;> rfl
  | 4, _, _ => by apply validWit_eq_of_eq evT2_0_4_ok <;> rfl
  | 5, _, _ => by apply validWit_eq_of_eq evT2_0_5_ok <;> rfl
  | 6, _, _ => by apply validWit_eq_of_eq evT2_0_6_ok <;> rfl
  | 7, _, _ => by apply validWit_eq_of_eq evT2_0_7_ok <;> rfl
  | 8, _, _ => by apply validWit_eq_of_eq evT2_0_8_ok <;> rfl
  | 9, _, _ => by apply validWit_eq_of_eq evT2_0_9_ok <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t2_valid_1 (hb : 1 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    validWit 100000000 1 (1000 + 900 * 1) (1000 + 900 * (1 + 1)) (10 * s) (10 * (s + 1))
      (evenT2Wit ⟨1, hb⟩ s).1 (evenT2Wit ⟨1, hb⟩ s).2 = true
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply validWit_eq_of_eq evT2_1_1_ok <;> rfl
  | 2, _, _ => by apply validWit_eq_of_eq evT2_1_2_ok <;> rfl
  | 3, _, _ => by apply validWit_eq_of_eq evT2_1_3_ok <;> rfl
  | 4, _, _ => by apply validWit_eq_of_eq evT2_1_4_ok <;> rfl
  | 5, _, _ => by apply validWit_eq_of_eq evT2_1_5_ok <;> rfl
  | 6, _, _ => by apply validWit_eq_of_eq evT2_1_6_ok <;> rfl
  | 7, _, _ => by apply validWit_eq_of_eq evT2_1_7_ok <;> rfl
  | 8, _, _ => by apply validWit_eq_of_eq evT2_1_8_ok <;> rfl
  | 9, _, _ => by apply validWit_eq_of_eq evT2_1_9_ok <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t2_valid_2 (hb : 2 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    validWit 100000000 1 (1000 + 900 * 2) (1000 + 900 * (2 + 1)) (10 * s) (10 * (s + 1))
      (evenT2Wit ⟨2, hb⟩ s).1 (evenT2Wit ⟨2, hb⟩ s).2 = true
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply validWit_eq_of_eq evT2_2_1_ok <;> rfl
  | 2, _, _ => by apply validWit_eq_of_eq evT2_2_2_ok <;> rfl
  | 3, _, _ => by apply validWit_eq_of_eq evT2_2_3_ok <;> rfl
  | 4, _, _ => by apply validWit_eq_of_eq evT2_2_4_ok <;> rfl
  | 5, _, _ => by apply validWit_eq_of_eq evT2_2_5_ok <;> rfl
  | 6, _, _ => by apply validWit_eq_of_eq evT2_2_6_ok <;> rfl
  | 7, _, _ => by apply validWit_eq_of_eq evT2_2_7_ok <;> rfl
  | 8, _, _ => by apply validWit_eq_of_eq evT2_2_8_ok <;> rfl
  | 9, _, _ => by apply validWit_eq_of_eq evT2_2_9_ok <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t2_valid_3 (hb : 3 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    validWit 100000000 1 (1000 + 900 * 3) (1000 + 900 * (3 + 1)) (10 * s) (10 * (s + 1))
      (evenT2Wit ⟨3, hb⟩ s).1 (evenT2Wit ⟨3, hb⟩ s).2 = true
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply validWit_eq_of_eq evT2_3_1_ok <;> rfl
  | 2, _, _ => by apply validWit_eq_of_eq evT2_3_2_ok <;> rfl
  | 3, _, _ => by apply validWit_eq_of_eq evT2_3_3_ok <;> rfl
  | 4, _, _ => by apply validWit_eq_of_eq evT2_3_4_ok <;> rfl
  | 5, _, _ => by apply validWit_eq_of_eq evT2_3_5_ok <;> rfl
  | 6, _, _ => by apply validWit_eq_of_eq evT2_3_6_ok <;> rfl
  | 7, _, _ => by apply validWit_eq_of_eq evT2_3_7_ok <;> rfl
  | 8, _, _ => by apply validWit_eq_of_eq evT2_3_8_ok <;> rfl
  | 9, _, _ => by apply validWit_eq_of_eq evT2_3_9_ok <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t2_valid_4 (hb : 4 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    validWit 100000000 1 (1000 + 900 * 4) (1000 + 900 * (4 + 1)) (10 * s) (10 * (s + 1))
      (evenT2Wit ⟨4, hb⟩ s).1 (evenT2Wit ⟨4, hb⟩ s).2 = true
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply validWit_eq_of_eq evT2_4_1_ok <;> rfl
  | 2, _, _ => by apply validWit_eq_of_eq evT2_4_2_ok <;> rfl
  | 3, _, _ => by apply validWit_eq_of_eq evT2_4_3_ok <;> rfl
  | 4, _, _ => by apply validWit_eq_of_eq evT2_4_4_ok <;> rfl
  | 5, _, _ => by apply validWit_eq_of_eq evT2_4_5_ok <;> rfl
  | 6, _, _ => by apply validWit_eq_of_eq evT2_4_6_ok <;> rfl
  | 7, _, _ => by apply validWit_eq_of_eq evT2_4_7_ok <;> rfl
  | 8, _, _ => by apply validWit_eq_of_eq evT2_4_8_ok <;> rfl
  | 9, _, _ => by apply validWit_eq_of_eq evT2_4_9_ok <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t2_valid_5 (hb : 5 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    validWit 100000000 1 (1000 + 900 * 5) (1000 + 900 * (5 + 1)) (10 * s) (10 * (s + 1))
      (evenT2Wit ⟨5, hb⟩ s).1 (evenT2Wit ⟨5, hb⟩ s).2 = true
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply validWit_eq_of_eq evT2_5_1_ok <;> rfl
  | 2, _, _ => by apply validWit_eq_of_eq evT2_5_2_ok <;> rfl
  | 3, _, _ => by apply validWit_eq_of_eq evT2_5_3_ok <;> rfl
  | 4, _, _ => by apply validWit_eq_of_eq evT2_5_4_ok <;> rfl
  | 5, _, _ => by apply validWit_eq_of_eq evT2_5_5_ok <;> rfl
  | 6, _, _ => by apply validWit_eq_of_eq evT2_5_6_ok <;> rfl
  | 7, _, _ => by apply validWit_eq_of_eq evT2_5_7_ok <;> rfl
  | 8, _, _ => by apply validWit_eq_of_eq evT2_5_8_ok <;> rfl
  | 9, _, _ => by apply validWit_eq_of_eq evT2_5_9_ok <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t2_valid_6 (hb : 6 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    validWit 100000000 1 (1000 + 900 * 6) (1000 + 900 * (6 + 1)) (10 * s) (10 * (s + 1))
      (evenT2Wit ⟨6, hb⟩ s).1 (evenT2Wit ⟨6, hb⟩ s).2 = true
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply validWit_eq_of_eq evT2_6_1_ok <;> rfl
  | 2, _, _ => by apply validWit_eq_of_eq evT2_6_2_ok <;> rfl
  | 3, _, _ => by apply validWit_eq_of_eq evT2_6_3_ok <;> rfl
  | 4, _, _ => by apply validWit_eq_of_eq evT2_6_4_ok <;> rfl
  | 5, _, _ => by apply validWit_eq_of_eq evT2_6_5_ok <;> rfl
  | 6, _, _ => by apply validWit_eq_of_eq evT2_6_6_ok <;> rfl
  | 7, _, _ => by apply validWit_eq_of_eq evT2_6_7_ok <;> rfl
  | 8, _, _ => by apply validWit_eq_of_eq evT2_6_8_ok <;> rfl
  | 9, _, _ => by apply validWit_eq_of_eq evT2_6_9_ok <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t2_valid_7 (hb : 7 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    validWit 100000000 1 (1000 + 900 * 7) (1000 + 900 * (7 + 1)) (10 * s) (10 * (s + 1))
      (evenT2Wit ⟨7, hb⟩ s).1 (evenT2Wit ⟨7, hb⟩ s).2 = true
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply validWit_eq_of_eq evT2_7_1_ok <;> rfl
  | 2, _, _ => by apply validWit_eq_of_eq evT2_7_2_ok <;> rfl
  | 3, _, _ => by apply validWit_eq_of_eq evT2_7_3_ok <;> rfl
  | 4, _, _ => by apply validWit_eq_of_eq evT2_7_4_ok <;> rfl
  | 5, _, _ => by apply validWit_eq_of_eq evT2_7_5_ok <;> rfl
  | 6, _, _ => by apply validWit_eq_of_eq evT2_7_6_ok <;> rfl
  | 7, _, _ => by apply validWit_eq_of_eq evT2_7_7_ok <;> rfl
  | 8, _, _ => by apply validWit_eq_of_eq evT2_7_8_ok <;> rfl
  | 9, _, _ => by apply validWit_eq_of_eq evT2_7_9_ok <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t2_valid_8 (hb : 8 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    validWit 100000000 1 (1000 + 900 * 8) (1000 + 900 * (8 + 1)) (10 * s) (10 * (s + 1))
      (evenT2Wit ⟨8, hb⟩ s).1 (evenT2Wit ⟨8, hb⟩ s).2 = true
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply validWit_eq_of_eq evT2_8_1_ok <;> rfl
  | 2, _, _ => by apply validWit_eq_of_eq evT2_8_2_ok <;> rfl
  | 3, _, _ => by apply validWit_eq_of_eq evT2_8_3_ok <;> rfl
  | 4, _, _ => by apply validWit_eq_of_eq evT2_8_4_ok <;> rfl
  | 5, _, _ => by apply validWit_eq_of_eq evT2_8_5_ok <;> rfl
  | 6, _, _ => by apply validWit_eq_of_eq evT2_8_6_ok <;> rfl
  | 7, _, _ => by apply validWit_eq_of_eq evT2_8_7_ok <;> rfl
  | 8, _, _ => by apply validWit_eq_of_eq evT2_8_8_ok <;> rfl
  | 9, _, _ => by apply validWit_eq_of_eq evT2_8_9_ok <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t2_valid_9 (hb : 9 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    validWit 100000000 1 (1000 + 900 * 9) (1000 + 900 * (9 + 1)) (10 * s) (10 * (s + 1))
      (evenT2Wit ⟨9, hb⟩ s).1 (evenT2Wit ⟨9, hb⟩ s).2 = true
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply validWit_eq_of_eq evT2_9_1_ok <;> rfl
  | 2, _, _ => by apply validWit_eq_of_eq evT2_9_2_ok <;> rfl
  | 3, _, _ => by apply validWit_eq_of_eq evT2_9_3_ok <;> rfl
  | 4, _, _ => by apply validWit_eq_of_eq evT2_9_4_ok <;> rfl
  | 5, _, _ => by apply validWit_eq_of_eq evT2_9_5_ok <;> rfl
  | 6, _, _ => by apply validWit_eq_of_eq evT2_9_6_ok <;> rfl
  | 7, _, _ => by apply validWit_eq_of_eq evT2_9_7_ok <;> rfl
  | 8, _, _ => by apply validWit_eq_of_eq evT2_9_8_ok <;> rfl
  | 9, _, _ => by apply validWit_eq_of_eq evT2_9_9_ok <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t2_valid : ∀ (b : Fin 10) (s : Nat), 1 ≤ s → s ≤ 9 →
    validWit 100000000 1 (1000 + 900 * b.1) (1000 + 900 * (b.1 + 1)) (10 * s) (10 * (s + 1))
      (evenT2Wit b s).1 (evenT2Wit b s).2 = true
  | ⟨0, h⟩, s, hs1, hs9 => even_t2_valid_0 h s hs1 hs9
  | ⟨1, h⟩, s, hs1, hs9 => even_t2_valid_1 h s hs1 hs9
  | ⟨2, h⟩, s, hs1, hs9 => even_t2_valid_2 h s hs1 hs9
  | ⟨3, h⟩, s, hs1, hs9 => even_t2_valid_3 h s hs1 hs9
  | ⟨4, h⟩, s, hs1, hs9 => even_t2_valid_4 h s hs1 hs9
  | ⟨5, h⟩, s, hs1, hs9 => even_t2_valid_5 h s hs1 hs9
  | ⟨6, h⟩, s, hs1, hs9 => even_t2_valid_6 h s hs1 hs9
  | ⟨7, h⟩, s, hs1, hs9 => even_t2_valid_7 h s hs1 hs9
  | ⟨8, h⟩, s, hs1, hs9 => even_t2_valid_8 h s hs1 hs9
  | ⟨9, h⟩, s, hs1, hs9 => even_t2_valid_9 h s hs1 hs9
  | ⟨n + 10, h⟩, _, _, _ => by omega

theorem even_t0_sound_0 (hb : 0 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    (∀ d < 10,
      let p := (evenT0Wits ⟨0, hb⟩ s).getD d (0, 0)
      validWit 100000000 1 (1000 + 900 * 0) (1000 + 900 * (0 + 1))
        (100 * (10 * s + d)) (100 * (10 * s + d + 1)) p.1 p.2 = true) ∧
    ((evenReWit ⟨0, hb⟩).1 - (evenReWit ⟨0, hb⟩).2) +
    ((evenT2Wit ⟨0, hb⟩ s).1 - (evenT2Wit ⟨0, hb⟩ s).2) +
    ∑ d ∈ Finset.range 10, (((evenT0Wits ⟨0, hb⟩ s).getD d (0, 0)).1 - ((evenT0Wits ⟨0, hb⟩ s).getD d (0, 0)).2) =
      (evenEvSum ⟨0, hb⟩).get s
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply checkRange10_t0_bridge evT0_0_1_ok 48305 34960 433590 313049 2064489 <;> rfl
  | 2, _, _ => by apply checkRange10_t0_bridge evT0_0_2_ok 48305 34960 432435 311448 134332 <;> rfl
  | 3, _, _ => by apply checkRange10_t0_bridge evT0_0_3_ok 48305 34960 431278 309838 134785 <;> rfl
  | 4, _, _ => by apply checkRange10_t0_bridge evT0_0_4_ok 48305 34960 430117 308220 135242 <;> rfl
  | 5, _, _ => by apply checkRange10_t0_bridge evT0_0_5_ok 48305 34960 428953 306594 135704 <;> rfl
  | 6, _, _ => by apply checkRange10_t0_bridge evT0_0_6_ok 48305 34960 427785 304959 136171 <;> rfl
  | 7, _, _ => by apply checkRange10_t0_bridge evT0_0_7_ok 48305 34960 426615 303315 136645 <;> rfl
  | 8, _, _ => by apply checkRange10_t0_bridge evT0_0_8_ok 48305 34960 425441 301662 137124 <;> rfl
  | 9, _, _ => by apply checkRange10_t0_bridge evT0_0_9_ok 48305 34960 424265 300000 137610 <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t0_sound_1 (hb : 1 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    (∀ d < 10,
      let p := (evenT0Wits ⟨1, hb⟩ s).getD d (0, 0)
      validWit 100000000 1 (1000 + 900 * 1) (1000 + 900 * (1 + 1))
        (100 * (10 * s + d)) (100 * (10 * s + d + 1)) p.1 p.2 = true) ∧
    ((evenReWit ⟨1, hb⟩).1 - (evenReWit ⟨1, hb⟩).2) +
    ((evenT2Wit ⟨1, hb⟩ s).1 - (evenT2Wit ⟨1, hb⟩ s).2) +
    ∑ d ∈ Finset.range 10, (((evenT0Wits ⟨1, hb⟩ s).getD d (0, 0)).1 - ((evenT0Wits ⟨1, hb⟩ s).getD d (0, 0)).2) =
      (evenEvSum ⟨1, hb⟩).get s
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply checkRange10_t0_bridge evT0_1_1_ok 58690 48304 527258 433589 2002092 <;> rfl
  | 2, _, _ => by apply checkRange10_t0_bridge evT0_1_2_ok 58690 48304 526308 432434 1734863 <;> rfl
  | 3, _, _ => by apply checkRange10_t0_bridge evT0_1_3_ok 58690 48304 525358 431277 104467 <;> rfl
  | 4, _, _ => by apply checkRange10_t0_bridge evT0_1_4_ok 58690 48304 524405 430116 104675 <;> rfl
  | 5, _, _ => by apply checkRange10_t0_bridge evT0_1_5_ok 58690 48304 523451 428952 104885 <;> rfl
  | 6, _, _ => by apply checkRange10_t0_bridge evT0_1_6_ok 58690 48304 522495 427784 105097 <;> rfl
  | 7, _, _ => by apply checkRange10_t0_bridge evT0_1_7_ok 58690 48304 521537 426614 105309 <;> rfl
  | 8, _, _ => by apply checkRange10_t0_bridge evT0_1_8_ok 58690 48304 520577 425440 105523 <;> rfl
  | 9, _, _ => by apply checkRange10_t0_bridge evT0_1_9_ok 58690 48304 519616 424264 105738 <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t0_sound_2 (hb : 2 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    (∀ d < 10,
      let p := (evenT0Wits ⟨2, hb⟩ s).getD d (0, 0)
      validWit 100000000 1 (1000 + 900 * 2) (1000 + 900 * (2 + 1))
        (100 * (10 * s + d)) (100 * (10 * s + d + 1)) p.1 p.2 = true) ∧
    ((evenReWit ⟨2, hb⟩).1 - (evenReWit ⟨2, hb⟩).2) +
    ((evenT2Wit ⟨2, hb⟩ s).1 - (evenT2Wit ⟨2, hb⟩ s).2) +
    ∑ d ∈ Finset.range 10, (((evenT0Wits ⟨2, hb⟩ s).getD d (0, 0)).1 - ((evenT0Wits ⟨2, hb⟩ s).getD d (0, 0)).2) =
      (evenEvSum ⟨2, hb⟩).get s
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply checkRange10_t0_bridge evT0_2_1_ok 67495 58689 606631 527257 1203075 <;> rfl
  | 2, _, _ => by apply checkRange10_t0_bridge evT0_2_2_ok 67495 58689 605806 526307 2139716 <;> rfl
  | 3, _, _ => by apply checkRange10_t0_bridge evT0_2_3_ok 67495 58689 604980 525357 1436189 <;> rfl
  | 4, _, _ => by apply checkRange10_t0_bridge evT0_2_4_ok 67495 58689 604153 524404 88555 <;> rfl
  | 5, _, _ => by apply checkRange10_t0_bridge evT0_2_5_ok 67495 58689 603325 523450 88681 <;> rfl
  | 6, _, _ => by apply checkRange10_t0_bridge evT0_2_6_ok 67495 58689 602495 522494 88807 <;> rfl
  | 7, _, _ => by apply checkRange10_t0_bridge evT0_2_7_ok 67495 58689 601665 521536 88935 <;> rfl
  | 8, _, _ => by apply checkRange10_t0_bridge evT0_2_8_ok 67495 58689 600833 520576 89063 <;> rfl
  | 9, _, _ => by apply checkRange10_t0_bridge evT0_2_9_ok 67495 58689 600000 519615 89191 <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t0_sound_3 (hb : 3 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    (∀ d < 10,
      let p := (evenT0Wits ⟨3, hb⟩ s).getD d (0, 0)
      validWit 100000000 1 (1000 + 900 * 3) (1000 + 900 * (3 + 1))
        (100 * (10 * s + d)) (100 * (10 * s + d + 1)) p.1 p.2 = true) ∧
    ((evenReWit ⟨3, hb⟩).1 - (evenReWit ⟨3, hb⟩).2) +
    ((evenT2Wit ⟨3, hb⟩ s).1 - (evenT2Wit ⟨3, hb⟩ s).2) +
    ∑ d ∈ Finset.range 10, (((evenT0Wits ⟨3, hb⟩ s).getD d (0, 0)).1 - ((evenT0Wits ⟨3, hb⟩ s).getD d (0, 0)).2) =
      (evenEvSum ⟨3, hb⟩).get s
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply checkRange10_t0_bridge evT0_3_1_ok 75278 67494 676757 606630 968089 <;> rfl
  | 2, _, _ => by apply checkRange10_t0_bridge evT0_3_2_ok 75278 67494 676018 605805 1230725 <;> rfl
  | 3, _, _ => by apply checkRange10_t0_bridge evT0_3_3_ok 75278 67494 675278 604979 2258645 <;> rfl
  | 4, _, _ => by apply checkRange10_t0_bridge evT0_3_4_ok 75278 67494 674537 604152 1161353 <;> rfl
  | 5, _, _ => by apply checkRange10_t0_bridge evT0_3_5_ok 75278 67494 673796 603324 78256 <;> rfl
  | 6, _, _ => by apply checkRange10_t0_bridge evT0_3_6_ok 75278 67494 673053 602494 78343 <;> rfl
  | 7, _, _ => by apply checkRange10_t0_bridge evT0_3_7_ok 75278 67494 672310 601664 78430 <;> rfl
  | 8, _, _ => by apply checkRange10_t0_bridge evT0_3_8_ok 75278 67494 671566 600832 78518 <;> rfl
  | 9, _, _ => by apply checkRange10_t0_bridge evT0_3_9_ok 75278 67494 670821 600000 78605 <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t0_sound_4 (hb : 4 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    (∀ d < 10,
      let p := (evenT0Wits ⟨4, hb⟩ s).getD d (0, 0)
      validWit 100000000 1 (1000 + 900 * 4) (1000 + 900 * (4 + 1))
        (100 * (10 * s + d)) (100 * (10 * s + d + 1)) p.1 p.2 = true) ∧
    ((evenReWit ⟨4, hb⟩).1 - (evenReWit ⟨4, hb⟩).2) +
    ((evenT2Wit ⟨4, hb⟩ s).1 - (evenT2Wit ⟨4, hb⟩ s).2) +
    ∑ d ∈ Finset.range 10, (((evenT0Wits ⟨4, hb⟩ s).getD d (0, 0)).1 - ((evenT0Wits ⟨4, hb⟩ s).getD d (0, 0)).2) =
      (evenEvSum ⟨4, hb⟩).get s
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply checkRange10_t0_bridge evT0_4_1_ok 82328 75277 740271 676756 834783 <;> rfl
  | 2, _, _ => by apply checkRange10_t0_bridge evT0_4_2_ok 82328 75277 739595 676017 979100 <;> rfl
  | 3, _, _ => by apply checkRange10_t0_bridge evT0_4_3_ok 82328 75277 738919 675277 1265772 <;> rfl
  | 4, _, _ => by apply checkRange10_t0_bridge evT0_4_4_ok 82328 75277 738242 674536 2353917 <;> rfl
  | 5, _, _ => by apply checkRange10_t0_bridge evT0_4_5_ok 82328 75277 737564 673795 909055 <;> rfl
  | 6, _, _ => by apply checkRange10_t0_bridge evT0_4_6_ok 82328 75277 736886 673052 70885 <;> rfl
  | 7, _, _ => by apply checkRange10_t0_bridge evT0_4_7_ok 82328 75277 736207 672309 70949 <;> rfl
  | 8, _, _ => by apply checkRange10_t0_bridge evT0_4_8_ok 82328 75277 735528 671565 71014 <;> rfl
  | 9, _, _ => by apply checkRange10_t0_bridge evT0_4_9_ok 82328 75277 734847 670820 71078 <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t0_sound_5 (hb : 5 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    (∀ d < 10,
      let p := (evenT0Wits ⟨5, hb⟩ s).getD d (0, 0)
      validWit 100000000 1 (1000 + 900 * 5) (1000 + 900 * (5 + 1))
        (100 * (10 * s + d)) (100 * (10 * s + d + 1)) p.1 p.2 = true) ∧
    ((evenReWit ⟨5, hb⟩).1 - (evenReWit ⟨5, hb⟩).2) +
    ((evenT2Wit ⟨5, hb⟩ s).1 - (evenT2Wit ⟨5, hb⟩ s).2) +
    ∑ d ∈ Finset.range 10, (((evenT0Wits ⟨5, hb⟩ s).getD d (0, 0)).1 - ((evenT0Wits ⟨5, hb⟩ s).getD d (0, 0)).2) =
      (evenEvSum ⟨5, hb⟩).get s
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply checkRange10_t0_bridge evT0_5_1_ok 88820 82327 798750 740270 745380 <;> rfl
  | 2, _, _ => by apply checkRange10_t0_bridge evT0_5_2_ok 88820 82327 798123 739594 840617 <;> rfl
  | 3, _, _ => by apply checkRange10_t0_bridge evT0_5_3_ok 88820 82327 797497 738918 993047 <;> rfl
  | 4, _, _ => by apply checkRange10_t0_bridge evT0_5_4_ok 88820 82327 796869 738241 1308160 <;> rfl
  | 5, _, _ => by apply checkRange10_t0_bridge evT0_5_5_ok 88820 82327 796242 737563 2421379 <;> rfl
  | 6, _, _ => by apply checkRange10_t0_bridge evT0_5_6_ok 88820 82327 795613 736885 679849 <;> rfl
  | 7, _, _ => by apply checkRange10_t0_bridge evT0_5_7_ok 88820 82327 794985 736206 65272 <;> rfl
  | 8, _, _ => by apply checkRange10_t0_bridge evT0_5_8_ok 88820 82327 794356 735527 65322 <;> rfl
  | 9, _, _ => by apply checkRange10_t0_bridge evT0_5_9_ok 88820 82327 793726 734846 65373 <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t0_sound_6 (hb : 6 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    (∀ d < 10,
      let p := (evenT0Wits ⟨6, hb⟩ s).getD d (0, 0)
      validWit 100000000 1 (1000 + 900 * 6) (1000 + 900 * (6 + 1))
        (100 * (10 * s + d)) (100 * (10 * s + d + 1)) p.1 p.2 = true) ∧
    ((evenReWit ⟨6, hb⟩).1 - (evenReWit ⟨6, hb⟩).2) +
    ((evenT2Wit ⟨6, hb⟩ s).1 - (evenT2Wit ⟨6, hb⟩ s).2) +
    ∑ d ∈ Finset.range 10, (((evenT0Wits ⟨6, hb⟩ s).getD d (0, 0)).1 - ((evenT0Wits ⟨6, hb⟩ s).getD d (0, 0)).2) =
      (evenEvSum ⟨6, hb⟩).get s
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply checkRange10_t0_bridge evT0_6_1_ok 94869 88819 853230 798749 679912 <;> rfl
  | 2, _, _ => by apply checkRange10_t0_bridge evT0_6_2_ok 94869 88819 852643 798122 748940 <;> rfl
  | 3, _, _ => by apply checkRange10_t0_bridge evT0_6_3_ok 94869 88819 852057 797496 848117 <;> rfl
  | 4, _, _ => by apply checkRange10_t0_bridge evT0_6_4_ok 94869 88819 851470 796868 1009486 <;> rfl
  | 5, _, _ => by apply checkRange10_t0_bridge evT0_6_5_ok 94869 88819 850882 796241 1358867 <;> rfl
  | 6, _, _ => by apply checkRange10_t0_bridge evT0_6_6_ok 94869 88819 850295 795612 2456384 <;> rfl
  | 7, _, _ => by apply checkRange10_t0_bridge evT0_6_7_ok 94869 88819 849706 794984 475400 <;> rfl
  | 8, _, _ => by apply checkRange10_t0_bridge evT0_6_8_ok 94869 88819 849118 794355 60813 <;> rfl
  | 9, _, _ => by apply checkRange10_t0_bridge evT0_6_9_ok 94869 88819 848529 793725 60854 <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t0_sound_7 (hb : 7 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    (∀ d < 10,
      let p := (evenT0Wits ⟨7, hb⟩ s).getD d (0, 0)
      validWit 100000000 1 (1000 + 900 * 7) (1000 + 900 * (7 + 1))
        (100 * (10 * s + d)) (100 * (10 * s + d + 1)) p.1 p.2 = true) ∧
    ((evenReWit ⟨7, hb⟩).1 - (evenReWit ⟨7, hb⟩).2) +
    ((evenT2Wit ⟨7, hb⟩ s).1 - (evenT2Wit ⟨7, hb⟩ s).2) +
    ∑ d ∈ Finset.range 10, (((evenT0Wits ⟨7, hb⟩ s).getD d (0, 0)).1 - ((evenT0Wits ⟨7, hb⟩ s).getD d (0, 0)).2) =
      (evenEvSum ⟨7, hb⟩).get s
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply checkRange10_t0_bridge evT0_7_1_ok 100555 94868 904434 853229 629246 <;> rfl
  | 2, _, _ => by apply checkRange10_t0_bridge evT0_7_2_ok 100555 94868 903881 852642 682284 <;> rfl
  | 3, _, _ => by apply checkRange10_t0_bridge evT0_7_3_ok 100555 94868 903328 852056 753579 <;> rfl
  | 4, _, _ => by apply checkRange10_t0_bridge evT0_7_4_ok 100555 94868 902774 851469 856982 <;> rfl
  | 5, _, _ => by apply checkRange10_t0_bridge evT0_7_5_ok 100555 94868 902220 850881 1028244 <;> rfl
  | 6, _, _ => by apply checkRange10_t0_bridge evT0_7_6_ok 100555 94868 901666 850294 1419954 <;> rfl
  | 7, _, _ => by apply checkRange10_t0_bridge evT0_7_7_ok 100555 94868 901111 849705 2452744 <;> rfl
  | 8, _, _ => by apply checkRange10_t0_bridge evT0_7_8_ok 100555 94868 900556 849117 298548 <;> rfl
  | 9, _, _ => by apply checkRange10_t0_bridge evT0_7_9_ok 100555 94868 900000 848528 57159 <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t0_sound_8 (hb : 8 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    (∀ d < 10,
      let p := (evenT0Wits ⟨8, hb⟩ s).getD d (0, 0)
      validWit 100000000 1 (1000 + 900 * 8) (1000 + 900 * (8 + 1))
        (100 * (10 * s + d)) (100 * (10 * s + d + 1)) p.1 p.2 = true) ∧
    ((evenReWit ⟨8, hb⟩).1 - (evenReWit ⟨8, hb⟩).2) +
    ((evenT2Wit ⟨8, hb⟩ s).1 - (evenT2Wit ⟨8, hb⟩ s).2) +
    ∑ d ∈ Finset.range 10, (((evenT0Wits ⟨8, hb⟩ s).getD d (0, 0)).1 - ((evenT0Wits ⟨8, hb⟩ s).getD d (0, 0)).2) =
      (evenEvSum ⟨8, hb⟩).get s
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply checkRange10_t0_bridge evT0_8_1_ok 105935 100554 952891 904433 588500 <;> rfl
  | 2, _, _ => by apply checkRange10_t0_bridge evT0_8_2_ok 105935 100554 952366 903880 630921 <;> rfl
  | 3, _, _ => by apply checkRange10_t0_bridge evT0_8_3_ok 105935 100554 951841 903327 685407 <;> rfl
  | 4, _, _ => by apply checkRange10_t0_bridge evT0_8_4_ok 105935 100554 951315 902773 759102 <;> rfl
  | 5, _, _ => by apply checkRange10_t0_bridge evT0_8_5_ok 105935 100554 950790 902219 867050 <;> rfl
  | 6, _, _ => by apply checkRange10_t0_bridge evT0_8_6_ok 105935 100554 950264 901665 1049310 <;> rfl
  | 7, _, _ => by apply checkRange10_t0_bridge evT0_8_7_ok 105935 100554 949737 901110 1495297 <;> rfl
  | 8, _, _ => by apply checkRange10_t0_bridge evT0_8_8_ok 105935 100554 949211 900555 2400868 <;> rfl
  | 9, _, _ => by apply checkRange10_t0_bridge evT0_8_9_ok 105935 100554 948684 900000 154065 <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t0_sound_9 (hb : 9 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    (∀ d < 10,
      let p := (evenT0Wits ⟨9, hb⟩ s).getD d (0, 0)
      validWit 100000000 1 (1000 + 900 * 9) (1000 + 900 * (9 + 1))
        (100 * (10 * s + d)) (100 * (10 * s + d + 1)) p.1 p.2 = true) ∧
    ((evenReWit ⟨9, hb⟩).1 - (evenReWit ⟨9, hb⟩).2) +
    ((evenT2Wit ⟨9, hb⟩ s).1 - (evenT2Wit ⟨9, hb⟩ s).2) +
    ∑ d ∈ Finset.range 10, (((evenT0Wits ⟨9, hb⟩ s).getD d (0, 0)).1 - ((evenT0Wits ⟨9, hb⟩ s).getD d (0, 0)).2) =
      (evenEvSum ⟨9, hb⟩).get s
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply checkRange10_t0_bridge evT0_9_1_ok 111056 105934 999000 952890 554801 <;> rfl
  | 2, _, _ => by apply checkRange10_t0_bridge evT0_9_2_ok 111056 105934 998499 952365 589740 <;> rfl
  | 3, _, _ => by apply checkRange10_t0_bridge evT0_9_3_ok 111056 105934 997998 951840 633152 <;> rfl
  | 4, _, _ => by apply checkRange10_t0_bridge evT0_9_4_ok 111056 105934 997497 951314 689157 <;> rfl
  | 5, _, _ => by apply checkRange10_t0_bridge evT0_9_5_ok 111056 105934 996996 950789 765393 <;> rfl
  | 6, _, _ => by apply checkRange10_t0_bridge evT0_9_6_ok 111056 105934 996494 950263 878237 <;> rfl
  | 7, _, _ => by apply checkRange10_t0_bridge evT0_9_7_ok 111056 105934 995992 949736 1072794 <;> rfl
  | 8, _, _ => by apply checkRange10_t0_bridge evT0_9_8_ok 111056 105934 995490 949210 1593367 <;> rfl
  | 9, _, _ => by apply checkRange10_t0_bridge evT0_9_9_ok 111056 105934 994988 948683 2282030 <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t0_sound : ∀ (b : Fin 10) (s : Nat), 1 ≤ s → s ≤ 9 →
    (∀ d < 10,
      let p := (evenT0Wits b s).getD d (0, 0)
      validWit 100000000 1 (1000 + 900 * b.1) (1000 + 900 * (b.1 + 1))
        (100 * (10 * s + d)) (100 * (10 * s + d + 1)) p.1 p.2 = true) ∧
    ((evenReWit b).1 - (evenReWit b).2) +
    ((evenT2Wit b s).1 - (evenT2Wit b s).2) +
    ∑ d ∈ Finset.range 10, (((evenT0Wits b s).getD d (0, 0)).1 - ((evenT0Wits b s).getD d (0, 0)).2) =
      (evenEvSum b).get s
  | ⟨0, h⟩, s, hs1, hs9 => even_t0_sound_0 h s hs1 hs9
  | ⟨1, h⟩, s, hs1, hs9 => even_t0_sound_1 h s hs1 hs9
  | ⟨2, h⟩, s, hs1, hs9 => even_t0_sound_2 h s hs1 hs9
  | ⟨3, h⟩, s, hs1, hs9 => even_t0_sound_3 h s hs1 hs9
  | ⟨4, h⟩, s, hs1, hs9 => even_t0_sound_4 h s hs1 hs9
  | ⟨5, h⟩, s, hs1, hs9 => even_t0_sound_5 h s hs1 hs9
  | ⟨6, h⟩, s, hs1, hs9 => even_t0_sound_6 h s hs1 hs9
  | ⟨7, h⟩, s, hs1, hs9 => even_t0_sound_7 h s hs1 hs9
  | ⟨8, h⟩, s, hs1, hs9 => even_t0_sound_8 h s hs1 hs9
  | ⟨9, h⟩, s, hs1, hs9 => even_t0_sound_9 h s hs1 hs9
  | ⟨n + 10, h⟩, _, _, _ => by omega

theorem even_t1_sound_0 (hb : 0 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    (∀ d < 10,
      let p := (evenT1Wits ⟨0, hb⟩ s).getD d (0, 0)
      validWit 100000000 1 (1000 + 900 * 0) (1000 + 900 * (0 + 1))
        (10 * (10 * s + d)) (10 * (10 * s + d + 1)) p.1 p.2 = true) ∧
    ((evenRoWit ⟨0, hb⟩).1 - (evenRoWit ⟨0, hb⟩).2) +
    ∑ d ∈ Finset.range 10, (((evenT1Wits ⟨0, hb⟩ s).getD d (0, 0)).1 - ((evenT1Wits ⟨0, hb⟩ s).getD d (0, 0)).2) =
      (evenOdSum ⟨0, hb⟩).get s
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply checkRange10_t1_bridge evT1_0_1_ok 483046 349602 1404165 <;> rfl
  | 2, _, _ => by apply checkRange10_t1_bridge evT1_0_2_ok 483046 349602 1460198 <;> rfl
  | 3, _, _ => by apply checkRange10_t1_bridge evT1_0_3_ok 483046 349602 1524881 <;> rfl
  | 4, _, _ => by apply checkRange10_t1_bridge evT1_0_4_ok 483046 349602 1600869 <;> rfl
  | 5, _, _ => by apply checkRange10_t1_bridge evT1_0_5_ok 483046 349602 1692268 <;> rfl
  | 6, _, _ => by apply checkRange10_t1_bridge evT1_0_6_ok 483046 349602 1805872 <;> rfl
  | 7, _, _ => by apply checkRange10_t1_bridge evT1_0_7_ok 483046 349602 1954435 <;> rfl
  | 8, _, _ => by apply checkRange10_t1_bridge evT1_0_8_ok 483046 349602 2167675 <;> rfl
  | 9, _, _ => by apply checkRange10_t1_bridge evT1_0_9_ok 483046 349602 2596675 <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t1_sound_1 (hb : 1 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    (∀ d < 10,
      let p := (evenT1Wits ⟨1, hb⟩ s).getD d (0, 0)
      validWit 100000000 1 (1000 + 900 * 1) (1000 + 900 * (1 + 1))
        (10 * (10 * s + d)) (10 * (10 * s + d + 1)) p.1 p.2 = true) ∧
    ((evenRoWit ⟨1, hb⟩).1 - (evenRoWit ⟨1, hb⟩).2) +
    ∑ d ∈ Finset.range 10, (((evenT1Wits ⟨1, hb⟩ s).getD d (0, 0)).1 - ((evenT1Wits ⟨1, hb⟩ s).getD d (0, 0)).2) =
      (evenOdSum ⟨1, hb⟩).get s
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply checkRange10_t1_bridge evT1_1_1_ok 586894 483045 1069562 <;> rfl
  | 2, _, _ => by apply checkRange10_t1_bridge evT1_1_2_ok 586894 483045 1092873 <;> rfl
  | 3, _, _ => by apply checkRange10_t1_bridge evT1_1_3_ok 586894 483045 1117984 <;> rfl
  | 4, _, _ => by apply checkRange10_t1_bridge evT1_1_4_ok 586894 483045 1145161 <;> rfl
  | 5, _, _ => by apply checkRange10_t1_bridge evT1_1_5_ok 586894 483045 1174688 <;> rfl
  | 6, _, _ => by apply checkRange10_t1_bridge evT1_1_6_ok 586894 483045 1206950 <;> rfl
  | 7, _, _ => by apply checkRange10_t1_bridge evT1_1_7_ok 586894 483045 1242399 <;> rfl
  | 8, _, _ => by apply checkRange10_t1_bridge evT1_1_8_ok 586894 483045 1281613 <;> rfl
  | 9, _, _ => by apply checkRange10_t1_bridge evT1_1_9_ok 586894 483045 1325343 <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t1_sound_2 (hb : 2 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    (∀ d < 10,
      let p := (evenT1Wits ⟨2, hb⟩ s).getD d (0, 0)
      validWit 100000000 1 (1000 + 900 * 2) (1000 + 900 * (2 + 1))
        (10 * (10 * s + d)) (10 * (10 * s + d + 1)) p.1 p.2 = true) ∧
    ((evenRoWit ⟨2, hb⟩).1 - (evenRoWit ⟨2, hb⟩).2) +
    ∑ d ∈ Finset.range 10, (((evenT1Wits ⟨2, hb⟩ s).getD d (0, 0)).1 - ((evenT1Wits ⟨2, hb⟩ s).getD d (0, 0)).2) =
      (evenOdSum ⟨2, hb⟩).get s
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply checkRange10_t1_bridge evT1_2_1_ok 674949 586893 899126 <;> rfl
  | 2, _, _ => by apply checkRange10_t1_bridge evT1_2_2_ok 674949 586893 912708 <;> rfl
  | 3, _, _ => by apply checkRange10_t1_bridge evT1_2_3_ok 674949 586893 927005 <;> rfl
  | 4, _, _ => by apply checkRange10_t1_bridge evT1_2_4_ok 674949 586893 942071 <;> rfl
  | 5, _, _ => by apply checkRange10_t1_bridge evT1_2_5_ok 674949 586893 957991 <;> rfl
  | 6, _, _ => by apply checkRange10_t1_bridge evT1_2_6_ok 674949 586893 974845 <;> rfl
  | 7, _, _ => by apply checkRange10_t1_bridge evT1_2_7_ok 674949 586893 992729 <;> rfl
  | 8, _, _ => by apply checkRange10_t1_bridge evT1_2_8_ok 674949 586893 1011757 <;> rfl
  | 9, _, _ => by apply checkRange10_t1_bridge evT1_2_9_ok 674949 586893 1032055 <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t1_sound_3 (hb : 3 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    (∀ d < 10,
      let p := (evenT1Wits ⟨3, hb⟩ s).getD d (0, 0)
      validWit 100000000 1 (1000 + 900 * 3) (1000 + 900 * (3 + 1))
        (10 * (10 * s + d)) (10 * (10 * s + d + 1)) p.1 p.2 = true) ∧
    ((evenRoWit ⟨3, hb⟩).1 - (evenRoWit ⟨3, hb⟩).2) +
    ∑ d ∈ Finset.range 10, (((evenT1Wits ⟨3, hb⟩ s).getD d (0, 0)).1 - ((evenT1Wits ⟨3, hb⟩ s).getD d (0, 0)).2) =
      (evenOdSum ⟨3, hb⟩).get s
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply checkRange10_t1_bridge evT1_3_1_ok 752773 674948 790943 <;> rfl
  | 2, _, _ => by apply checkRange10_t1_bridge evT1_3_2_ok 752773 674948 800095 <;> rfl
  | 3, _, _ => by apply checkRange10_t1_bridge evT1_3_3_ok 752773 674948 809620 <;> rfl
  | 4, _, _ => by apply checkRange10_t1_bridge evT1_3_4_ok 752773 674948 819530 <;> rfl
  | 5, _, _ => by apply checkRange10_t1_bridge evT1_3_5_ok 752773 674948 829855 <;> rfl
  | 6, _, _ => by apply checkRange10_t1_bridge evT1_3_6_ok 752773 674948 840628 <;> rfl
  | 7, _, _ => by apply checkRange10_t1_bridge evT1_3_7_ok 752773 674948 851876 <;> rfl
  | 8, _, _ => by apply checkRange10_t1_bridge evT1_3_8_ok 752773 674948 863646 <;> rfl
  | 9, _, _ => by apply checkRange10_t1_bridge evT1_3_9_ok 752773 674948 875967 <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t1_sound_4 (hb : 4 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    (∀ d < 10,
      let p := (evenT1Wits ⟨4, hb⟩ s).getD d (0, 0)
      validWit 100000000 1 (1000 + 900 * 4) (1000 + 900 * (4 + 1))
        (10 * (10 * s + d)) (10 * (10 * s + d + 1)) p.1 p.2 = true) ∧
    ((evenRoWit ⟨4, hb⟩).1 - (evenRoWit ⟨4, hb⟩).2) +
    ∑ d ∈ Finset.range 10, (((evenT1Wits ⟨4, hb⟩ s).getD d (0, 0)).1 - ((evenT1Wits ⟨4, hb⟩ s).getD d (0, 0)).2) =
      (evenOdSum ⟨4, hb⟩).get s
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply checkRange10_t1_bridge evT1_4_1_ok 823273 752772 714386 <;> rfl
  | 2, _, _ => by apply checkRange10_t1_bridge evT1_4_2_ok 823273 752772 721097 <;> rfl
  | 3, _, _ => by apply checkRange10_t1_bridge evT1_4_3_ok 823273 752772 728019 <;> rfl
  | 4, _, _ => by apply checkRange10_t1_bridge evT1_4_4_ok 823273 752772 735169 <;> rfl
  | 5, _, _ => by apply checkRange10_t1_bridge evT1_4_5_ok 823273 752772 742560 <;> rfl
  | 6, _, _ => by apply checkRange10_t1_bridge evT1_4_6_ok 823273 752772 750202 <;> rfl
  | 7, _, _ => by apply checkRange10_t1_bridge evT1_4_7_ok 823273 752772 758113 <;> rfl
  | 8, _, _ => by apply checkRange10_t1_bridge evT1_4_8_ok 823273 752772 766304 <;> rfl
  | 9, _, _ => by apply checkRange10_t1_bridge evT1_4_9_ok 823273 752772 774800 <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t1_sound_5 (hb : 5 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    (∀ d < 10,
      let p := (evenT1Wits ⟨5, hb⟩ s).getD d (0, 0)
      validWit 100000000 1 (1000 + 900 * 5) (1000 + 900 * (5 + 1))
        (10 * (10 * s + d)) (10 * (10 * s + d + 1)) p.1 p.2 = true) ∧
    ((evenRoWit ⟨5, hb⟩).1 - (evenRoWit ⟨5, hb⟩).2) +
    ∑ d ∈ Finset.range 10, (((evenT1Wits ⟨5, hb⟩ s).getD d (0, 0)).1 - ((evenT1Wits ⟨5, hb⟩ s).getD d (0, 0)).2) =
      (evenOdSum ⟨5, hb⟩).get s
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply checkRange10_t1_bridge evT1_5_1_ok 888195 823272 656519 <;> rfl
  | 2, _, _ => by apply checkRange10_t1_bridge evT1_5_2_ok 888195 823272 661706 <;> rfl
  | 3, _, _ => by apply checkRange10_t1_bridge evT1_5_3_ok 888195 823272 667033 <;> rfl
  | 4, _, _ => by apply checkRange10_t1_bridge evT1_5_4_ok 888195 823272 672505 <;> rfl
  | 5, _, _ => by apply checkRange10_t1_bridge evT1_5_5_ok 888195 823272 678129 <;> rfl
  | 6, _, _ => by apply checkRange10_t1_bridge evT1_5_6_ok 888195 823272 683913 <;> rfl
  | 7, _, _ => by apply checkRange10_t1_bridge evT1_5_7_ok 888195 823272 689866 <;> rfl
  | 8, _, _ => by apply checkRange10_t1_bridge evT1_5_8_ok 888195 823272 695994 <;> rfl
  | 9, _, _ => by apply checkRange10_t1_bridge evT1_5_9_ok 888195 823272 702306 <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t1_sound_6 (hb : 6 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    (∀ d < 10,
      let p := (evenT1Wits ⟨6, hb⟩ s).getD d (0, 0)
      validWit 100000000 1 (1000 + 900 * 6) (1000 + 900 * (6 + 1))
        (10 * (10 * s + d)) (10 * (10 * s + d + 1)) p.1 p.2 = true) ∧
    ((evenRoWit ⟨6, hb⟩).1 - (evenRoWit ⟨6, hb⟩).2) +
    ∑ d ∈ Finset.range 10, (((evenT1Wits ⟨6, hb⟩ s).getD d (0, 0)).1 - ((evenT1Wits ⟨6, hb⟩ s).getD d (0, 0)).2) =
      (evenOdSum ⟨6, hb⟩).get s
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply checkRange10_t1_bridge evT1_6_1_ok 948684 888194 610782 <;> rfl
  | 2, _, _ => by apply checkRange10_t1_bridge evT1_6_2_ok 948684 888194 614950 <;> rfl
  | 3, _, _ => by apply checkRange10_t1_bridge evT1_6_3_ok 948684 888194 619212 <;> rfl
  | 4, _, _ => by apply checkRange10_t1_bridge evT1_6_4_ok 948684 888194 623575 <;> rfl
  | 5, _, _ => by apply checkRange10_t1_bridge evT1_6_5_ok 948684 888194 628040 <;> rfl
  | 6, _, _ => by apply checkRange10_t1_bridge evT1_6_6_ok 948684 888194 632614 <;> rfl
  | 7, _, _ => by apply checkRange10_t1_bridge evT1_6_7_ok 948684 888194 637301 <;> rfl
  | 8, _, _ => by apply checkRange10_t1_bridge evT1_6_8_ok 948684 888194 642105 <;> rfl
  | 9, _, _ => by apply checkRange10_t1_bridge evT1_6_9_ok 948684 888194 647031 <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t1_sound_7 (hb : 7 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    (∀ d < 10,
      let p := (evenT1Wits ⟨7, hb⟩ s).getD d (0, 0)
      validWit 100000000 1 (1000 + 900 * 7) (1000 + 900 * (7 + 1))
        (10 * (10 * s + d)) (10 * (10 * s + d + 1)) p.1 p.2 = true) ∧
    ((evenRoWit ⟨7, hb⟩).1 - (evenRoWit ⟨7, hb⟩).2) +
    ∑ d ∈ Finset.range 10, (((evenT1Wits ⟨7, hb⟩ s).getD d (0, 0)).1 - ((evenT1Wits ⟨7, hb⟩ s).getD d (0, 0)).2) =
      (evenOdSum ⟨7, hb⟩).get s
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply checkRange10_t1_bridge evT1_7_1_ok 1005541 948683 573455 <;> rfl
  | 2, _, _ => by apply checkRange10_t1_bridge evT1_7_2_ok 1005541 948683 576892 <;> rfl
  | 3, _, _ => by apply checkRange10_t1_bridge evT1_7_3_ok 1005541 948683 580404 <;> rfl
  | 4, _, _ => by apply checkRange10_t1_bridge evT1_7_4_ok 1005541 948683 583988 <;> rfl
  | 5, _, _ => by apply checkRange10_t1_bridge evT1_7_5_ok 1005541 948683 587645 <;> rfl
  | 6, _, _ => by apply checkRange10_t1_bridge evT1_7_6_ok 1005541 948683 591380 <;> rfl
  | 7, _, _ => by apply checkRange10_t1_bridge evT1_7_7_ok 1005541 948683 595194 <;> rfl
  | 8, _, _ => by apply checkRange10_t1_bridge evT1_7_8_ok 1005541 948683 599093 <;> rfl
  | 9, _, _ => by apply checkRange10_t1_bridge evT1_7_9_ok 1005541 948683 603077 <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t1_sound_8 (hb : 8 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    (∀ d < 10,
      let p := (evenT1Wits ⟨8, hb⟩ s).getD d (0, 0)
      validWit 100000000 1 (1000 + 900 * 8) (1000 + 900 * (8 + 1))
        (10 * (10 * s + d)) (10 * (10 * s + d + 1)) p.1 p.2 = true) ∧
    ((evenRoWit ⟨8, hb⟩).1 - (evenRoWit ⟨8, hb⟩).2) +
    ∑ d ∈ Finset.range 10, (((evenT1Wits ⟨8, hb⟩ s).getD d (0, 0)).1 - ((evenT1Wits ⟨8, hb⟩ s).getD d (0, 0)).2) =
      (evenOdSum ⟨8, hb⟩).get s
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply checkRange10_t1_bridge evT1_8_1_ok 1059350 1005540 542229 <;> rfl
  | 2, _, _ => by apply checkRange10_t1_bridge evT1_8_2_ok 1059350 1005540 545136 <;> rfl
  | 3, _, _ => by apply checkRange10_t1_bridge evT1_8_3_ok 1059350 1005540 548090 <;> rfl
  | 4, _, _ => by apply checkRange10_t1_bridge evT1_8_4_ok 1059350 1005540 551102 <;> rfl
  | 5, _, _ => by apply checkRange10_t1_bridge evT1_8_5_ok 1059350 1005540 554169 <;> rfl
  | 6, _, _ => by apply checkRange10_t1_bridge evT1_8_6_ok 1059350 1005540 557295 <;> rfl
  | 7, _, _ => by apply checkRange10_t1_bridge evT1_8_7_ok 1059350 1005540 560482 <;> rfl
  | 8, _, _ => by apply checkRange10_t1_bridge evT1_8_8_ok 1059350 1005540 563724 <;> rfl
  | 9, _, _ => by apply checkRange10_t1_bridge evT1_8_9_ok 1059350 1005540 567032 <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t1_sound_9 (hb : 9 < 10) : ∀ (s : Nat), 1 ≤ s → s ≤ 9 →
    (∀ d < 10,
      let p := (evenT1Wits ⟨9, hb⟩ s).getD d (0, 0)
      validWit 100000000 1 (1000 + 900 * 9) (1000 + 900 * (9 + 1))
        (10 * (10 * s + d)) (10 * (10 * s + d + 1)) p.1 p.2 = true) ∧
    ((evenRoWit ⟨9, hb⟩).1 - (evenRoWit ⟨9, hb⟩).2) +
    ∑ d ∈ Finset.range 10, (((evenT1Wits ⟨9, hb⟩ s).getD d (0, 0)).1 - ((evenT1Wits ⟨9, hb⟩ s).getD d (0, 0)).2) =
      (evenOdSum ⟨9, hb⟩).get s
  | 0, hs1, _ => by omega
  | 1, _, _ => by apply checkRange10_t1_bridge evT1_9_1_ok 1110556 1059349 515615 <;> rfl
  | 2, _, _ => by apply checkRange10_t1_bridge evT1_9_2_ok 1110556 1059349 518110 <;> rfl
  | 3, _, _ => by apply checkRange10_t1_bridge evT1_9_3_ok 1110556 1059349 520645 <;> rfl
  | 4, _, _ => by apply checkRange10_t1_bridge evT1_9_4_ok 1110556 1059349 523222 <;> rfl
  | 5, _, _ => by apply checkRange10_t1_bridge evT1_9_5_ok 1110556 1059349 525841 <;> rfl
  | 6, _, _ => by apply checkRange10_t1_bridge evT1_9_6_ok 1110556 1059349 528505 <;> rfl
  | 7, _, _ => by apply checkRange10_t1_bridge evT1_9_7_ok 1110556 1059349 531212 <;> rfl
  | 8, _, _ => by apply checkRange10_t1_bridge evT1_9_8_ok 1110556 1059349 533969 <;> rfl
  | 9, _, _ => by apply checkRange10_t1_bridge evT1_9_9_ok 1110556 1059349 536773 <;> rfl
  | n + 10, _, hs9 => by omega

theorem even_t1_sound : ∀ (b : Fin 10) (s : Nat), 1 ≤ s → s ≤ 9 →
    (∀ d < 10,
      let p := (evenT1Wits b s).getD d (0, 0)
      validWit 100000000 1 (1000 + 900 * b.1) (1000 + 900 * (b.1 + 1))
        (10 * (10 * s + d)) (10 * (10 * s + d + 1)) p.1 p.2 = true) ∧
    ((evenRoWit b).1 - (evenRoWit b).2) +
    ∑ d ∈ Finset.range 10, (((evenT1Wits b s).getD d (0, 0)).1 - ((evenT1Wits b s).getD d (0, 0)).2) =
      (evenOdSum b).get s
  | ⟨0, h⟩, s, hs1, hs9 => even_t1_sound_0 h s hs1 hs9
  | ⟨1, h⟩, s, hs1, hs9 => even_t1_sound_1 h s hs1 hs9
  | ⟨2, h⟩, s, hs1, hs9 => even_t1_sound_2 h s hs1 hs9
  | ⟨3, h⟩, s, hs1, hs9 => even_t1_sound_3 h s hs1 hs9
  | ⟨4, h⟩, s, hs1, hs9 => even_t1_sound_4 h s hs1 hs9
  | ⟨5, h⟩, s, hs1, hs9 => even_t1_sound_5 h s hs1 hs9
  | ⟨6, h⟩, s, hs1, hs9 => even_t1_sound_6 h s hs1 hs9
  | ⟨7, h⟩, s, hs1, hs9 => even_t1_sound_7 h s hs1 hs9
  | ⟨8, h⟩, s, hs1, hs9 => even_t1_sound_8 h s hs1 hs9
  | ⟨9, h⟩, s, hs1, hs9 => even_t1_sound_9 h s hs1 hs9
  | ⟨n + 10, h⟩, _, _, _ => by omega

end SquarePlusPalindromePositiveShare.Sec3Cert
