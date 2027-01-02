# Outside-Lean Barriers and Scope Boundaries (`SquarePlusPalindromePositiveShare`)

`Challenge.lean` states 24 compared theorems (covering the definitions and results of §§2–4 of the current paper—using companion numbering: all 11 Section 1 theorems, all 6 Section 2 theorems, and all 7 Section 3 / Theorem 2(b) finite-partition and lower-density theorems). The library `SquarePlusPalindromePositiveShare` proves all 24 **unconditionally in pure-kernel Lean 4** (`v4.35.0` + Mathlib), and `Solution.lean` re-exports these proved declarations, whose names and statements match those in `Challenge.lean`. The library and `Solution.lean` have zero `sorry` and zero `native_decide`, and the 24 proofs use no axioms beyond the standard `{propext, Classical.choice, Quot.sound}`. `Challenge.lean` is the statement file only: each of its 24 theorems has an intentional `sorry` placeholder instead of a proof.

In particular, Section 3 (Theorem 2(b)) — which rested on external rational certificates in the original companion write-up — has been completely internalized into pure-kernel Lean 4 via `Section3.lean`, `Section3CertEven.lean`, and `Section3CertOdd.lean`, so **zero numbered lemmas or theorems of the companion write-up remain outside the Lean kernel**.

## Scope Summary

- **Cited external hypotheses (`external_hypotheses`):** `0` (none).
- **Registered open problems (`open_problems`):** `0` (none).
- **Hypothesis-satisfiability witnesses:** All 17 binder-bearing compared theorems have direct, kernel-bound, axiom-clean canonical hypothesis-satisfiability witnesses (or binder-inhabitation checks) in `SquarePlusPalindromePositiveShare/Sanity.lean`. The remaining 7 compared theorems (`lemma1_4_root_classes_table`, `theorem1_c`, `theorem1_d`, `theorem2_a_liminf`, `theorem2_b_even_liminf`, `theorem2_b_odd_liminf`, `theorem2_b_lower_density`) are closed 0-binder propositions in the Lean kernel (`binders = 0`).

## Out-of-Scope Items in the Companion Archive

For clarity when reading the companion archive alongside this package, the following items are **not** claimed as proved theorems of this Lean formalization:

1. **Open Conjecture (C1) (representable set density):** Whether the representable set $R = \{k^2 + P\}$ has positive lower asymptotic density remains open. Separate exploratory Farey-energy notes in the companion archive (covering $q \le S^\theta$ for $\theta < 0.7076953$ and $|R \cap [1, X]| \gg X / \log X$, leaving the intermediate off-diagonal range $S^{0.705} < q < S/C$ open) remain outside the scope of this formalization.
2. **Open Conjecture (C2):** Whether the digit-length exception share $s(D)$ converges along even $D$ and along odd $D$ to two distinct limits strictly between $0$ and $1$ remains open.
3. **Empirical finite census ($D = 4, \dots, 9$):** The finite enumeration shares (`0.2668, 0.1022, 0.2718, 0.1328, 0.2934, 0.1390`, e.g. $26{,}401{,}923 / 90{,}000{,}000$ at $D = 8$ and $125{,}087{,}364 / 900{,}000{,}000$ at $D = 9$) are empirical computational census observations, not claimed theorems, and are explicitly separated in Section 4 of the companion write-up from the proved theorems of Sections 1–3.
