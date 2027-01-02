/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquarePlusPalindromePositiveShare.Section1
public import SquarePlusPalindromePositiveShare.Section2
public import SquarePlusPalindromePositiveShare.Section3

/-!
# Public theorem entrypoint for `SquarePlusPalindromePositiveShare`

Re-exports the library's 24 theorems, proved in pure kernel (`0 sorry`, `0 native_decide`,
no axioms beyond the standard `[propext, Classical.choice, Quot.sound]`), whose
statements match those in `Challenge.lean` verbatim:
* `lemma1_1_even_pal_dvd_11`
* `lemma1_2_eligible_pal`, `lemma1_2_eligible_count`
* `lemma1_3_root_span`
* `lemma1_4_root_classes_table`, `lemma1_4_root_classes_le`
* `theorem1_a`, `theorem1_b_nat`, `theorem1_b_real`, `theorem1_c`, `theorem1_d`
* `lemma2_1_block`, `lemma2_1_one_digit`, `lemma2_1_fixed_prefix`
* `theorem2_a_tight`, `theorem2_a_source`, `theorem2_a_liminf`
* `theorem2_b_finite_even_16`, `theorem2_b_finite_even_20`, `theorem2_b_finite_odd_19`
* `theorem2_b_even_liminf`, `theorem2_b_odd_liminf`
* `theorem2_b_shell_floors_to_density`, `theorem2_b_lower_density`

Generated and checked by AI systems.
-/
