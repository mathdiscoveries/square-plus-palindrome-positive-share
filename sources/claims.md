# Canonical Claim Ledger (`square-plus-palindrome-positive-share`)

Exact scope of all 24 mathematical theorems proved unconditionally in pure-kernel Lean 4 (`SquarePlusPalindromePositiveShare`, 24 compared theorems in `Challenge.lean` / `comparator.json`, covering Sections 0–3 of the companion write-up), together with explicit scope boundaries (`SquarePlusPalindromePositiveShare/BARRIERS.md`).

## Notation

- A base-10 palindrome is a natural number $P \in \mathbb{N}$ whose base-10 digit list `Nat.digits 10 P` (least-significant digit first, with no leading zeros and `Nat.digits 10 0 = []`) reads the same reversed (`IsPal P`). Under this convention $0$ and $1, \dots, 9$ are palindromes; `Nat.digits 10 0 = []` has length $0$ (even) in Lean versus length $1$ in the prose convention, which is benign since $11 \mid 0$ and Lemma 1.2 explicitly requires $1 \le P$.
- `InR n` says $n \in \mathbb{N}$ is a square plus a base-10 palindrome: $\exists k, P \in \mathbb{N}$ with `IsPal P` and $k^2 + P = n$ ($k = 0$ and $P = 0$ permitted).
- `InE n` says $n \in \mathbb{N}$ is a positive integer not expressible as a square plus a palindrome: $0 < n \wedge \neg \mathrm{InR}\,n$. The exception set is $E = \{35, 46, 61, 62, 63, 74, 76, 79, 94, 95, 96, 98, 116, 118, \dots\}$.
- Scales: `S h := 10^h` and `B h := 100^h = S(h)^2`.
- Nonzero quadratic non-residues modulo 11: `nonSqMod11 := {2, 6, 7, 8, 10}` ($N$).
- Root-class count modulo 11: `rootClassesMod11 r` ($g_r$) is $|\{a \in \{0, \dots, 10\} : (a^2 + r) \bmod 11 \in \mathrm{nonSqMod11}\}|$.
- Upper strip exceptions: `upperStripE h` is $\{n < B(h) : B(h) \le 2n \wedge n \bmod 11 \in \mathrm{nonSqMod11} \wedge \mathrm{InE}\,n\}$ (for $h \ge 1$, the elements of $E$ in $[B(h)/2, B(h))$ with $n \bmod 11 \in N$).
- Even-digit shell exceptions: `shellE h` is $\{n < B(h) : B(h) \le 10n \wedge \mathrm{InE}\,n\}$ (for $h \ge 1$, the elements of $E$ in the $2h$-digit shell $[B(h)/10, B(h))$).
- Cumulative exception count: `Ecount X` is $|E \cap [1, X]|$.
- Digit-length exception share: `digitShare D` ($s(D)$) is $|E \cap [10^{D-1}, 10^D)| / (9 \cdot 10^{D-1}) \in \mathbb{R}$ (for $D \ge 1$, the proportion of $D$-digit integers in $E$; `digitShare 0 = 0`).
- Odd-length palindrome families:
  - `oddLeadPals j A`: base-10 palindromes $P \in [10^{2j}, 10^{2j+1})$ (length $2j + 1$) with units (equivalently leading) digit $P \bmod 10 \in A$.
  - `fixedPrefixPals j t pref`: base-10 palindromes $P \in [10^{2j}, 10^{2j+1})$ (length $2j + 1$) whose first (equivalently last) $t$ digits match `pref : Fin t → ℕ`, encoded as $\forall i : \mathrm{Fin}\,t,\; (\mathrm{Nat.digits}\,10\,P)[i]? = \mathrm{some}\,(\mathrm{pref}\,i)$.

---

## Pure-Kernel Lean 4 Compared Claims (24 of 24 Proved Unconditionally in `SquarePlusPalindromePositiveShare`)

### Section 1: Lemmas 1.1–1.4 and Theorem 1 (`Section1.lean`, 11 theorems)

- **C01 (`lemma1_1_even_pal_dvd_11`):** Lemma 1.1: for every natural number $P$, if $P$ is a base-10 palindrome (`IsPal P`) and `(Nat.digits 10 P).length` is even, then $11 \mid P$.
- **C02 (`lemma1_2_eligible_pal`):** Lemma 1.2 (structure): for all natural numbers $h, n, k, P$ with $1 \le h$, $B(h) \le 2n$, $n < B(h)$, $n \bmod 11 \in \mathrm{nonSqMod11}$, `IsPal P`, and $k^2 + P = n$, we have `Odd (Nat.digits 10 P).length`, $1 \le P$, $10 P < B(h)$, $B(h) \le 2(k^2 + P)$, and $k^2 + P < B(h)$.
- **C03 (`lemma1_2_eligible_count`):** Lemma 1.2 (count): for every natural number $h \ge 1$, the number of natural numbers $P < B(h)$ with $10 P < B(h)$, `IsPal P`, $1 \le P$, and `Odd (Nat.digits 10 P).length` satisfies `card + 1 = S h` (so there are exactly $S(h) - 1 = 10^h - 1$ eligible positive odd-length palindromes strictly below $B(h)/10$).
- **C04 (`lemma1_3_root_span`):** Lemma 1.3 (square-root-free root span): for all natural numbers $s, P, k_1, k_2$ with $10 P < s^2$, $s^2 \le 2(k_1^2 + P)$, $k_2^2 + P < s^2$, and $k_1 < k_2$, we have $60 k_2 < 19 s + 60 k_1$ (equivalently $60(k_2 - k_1) < 19 s$).
- **C05 (`lemma1_4_root_classes_table`):** Lemma 1.4 (table): mapping `rootClassesMod11` over `[0, 1, ..., 10]` equals `[0, 6, 5, 6, 6, 6, 5, 5, 5, 6, 5]`.
- **C06 (`lemma1_4_root_classes_le`):** Lemma 1.4 (bound): for every natural number $r$, `rootClassesMod11 r ≤ 6`.
- **C07 (`theorem1_a`):** Theorem 1(a): for every natural number $h \ge 1$, the upper strip $[B(h)/2, B(h))$ contains at least $(3/55) B(h) - (641/110) S(h) + 1$ elements $n$ of $E$ with $n \bmod 11 \in \mathrm{nonSqMod11}$, stated over $\mathbb{N}$ cleared by $110$ as $6 B(h) + 110 \le 110 \cdot |\mathrm{upperStripE}\,h| + 641 S(h)$.
- **C08 (`theorem1_b_nat`):** Theorem 1(b) (natural step form): for all natural numbers $h \ge 1$ and $X \ge B(h) = 100^h$, $6 B(h) + 110 \le 110 \cdot \mathrm{Ecount}\,X + 641 S(h)$.
- **C09 (`theorem1_b_real`):** Theorem 1(b) (real smooth form): for every real $X \ge 100$, $(3/5500) X - (641/110) \sqrt{X} + 1 \le \mathrm{Ecount}\,\lfloor X \rfloor_+$.
- **C10 (`theorem1_c`):** Theorem 1(c): the lower asymptotic density of $E$ is at least $3/5500$, stated as `3 / 5500 ≤ Filter.liminf (fun X : ℕ => (Ecount X : ℝ) / (X : ℝ)) Filter.atTop`.
- **C11 (`theorem1_d`):** Theorem 1(d): the $\liminf$, over even digit counts $D = 2h$, of the share of $D$-digit integers in $E$ is at least $2/33$, stated as `2 / 33 ≤ Filter.liminf (fun h : ℕ => digitShare (2 * h)) Filter.atTop`.

### Section 2: Lemma 2.1 and Theorem 2(a) (`Section2.lean`, 6 theorems)

- **C12 (`lemma2_1_block`):** Lemma 2.1 (block form): for every natural number $j \ge 1$ and nonempty $A \subseteq \{1, \dots, 9\}$, `(oddLeadPals j A).card = A.card * 10 ^ j` and for every $r < 11$, `|11 * ((oddLeadPals j A).filter (fun P => P % 11 = r)).card - (oddLeadPals j A).card| ≤ 11` in $\mathbb{Z}$ (each residue class modulo $11$ deviates from its mean $|\Pi|/11$ by at most $1$).
- **C13 (`lemma2_1_one_digit`):** Lemma 2.1 (one-digit form): for every natural number $r < 11$, both `{0, ..., 9}` and `{1, ..., 9}` have residue-class deviations modulo $11$ at most $1$, stated in $\mathbb{Z}$ as `|11 * #{P ∈ range 10 : P % 11 = r} - 10| ≤ 11` and `|11 * #{P ∈ Icc 1 9 : P % 11 = r} - 9| ≤ 11`.
- **C14 (`lemma2_1_fixed_prefix`):** Lemma 2.1 (fixed-prefix form): for all natural numbers $j, t$ with $1 \le t \le j$ and any digit prefix `pref : Fin t → ℕ` with $1 \le \mathrm{pref}(0) \le 9$ (for `0 < t`) and $\mathrm{pref}(i) \le 9$ for all $i : \mathrm{Fin}\,t$, `(fixedPrefixPals j t pref).card = 10 ^ (j + 1 - t)` and for every $r < 11$, `|11 * ((fixedPrefixPals j t pref).filter (fun P => P % 11 = r)).card - (fixedPrefixPals j t pref).card| ≤ 10` in $\mathbb{Z}$ (deviation from the mean $10^{j+1-t}/11$ is at most $10/11$).
- **C15 (`theorem2_a_tight`):** Theorem 2(a) (tight proof constant): for every natural number $h \ge 4$, keeping $M_1 = S(h)/2 - 1$ exact in the pair bound $(a S/11 + 1)(5 M_1 + 55h) + (z S/11 + 1)(5 M_2 + 55)$ ($a = 0.752$, $z = 0.949$) and subtracting from $9 B/22 - 5$ yields `99 * B h ≤ 4400 * (shellE h).card + (16544 * h + 41374) * S h + 242000 * h + 242000`.
- **C16 (`theorem2_a_source`):** Theorem 2(a) (source statement constant): for every natural number $h \ge 4$, the $2h$-digit shell $[B(h)/10, B(h))$ contains at least $(9/400) B(h) - [5 S(h) + 55(h + 1) + 5 + 5(0.752 h + 0.949) S(h)]$ elements of $E$, cleared by $400$ over $\mathbb{N}$ as `9 * B h ≤ 400 * (shellE h).card + (1504 * h + 3898) * S h + 22000 * h + 24000`.
- **C17 (`theorem2_a_liminf`):** Theorem 2(a) ($\liminf$ corollary): the $\liminf$, over even digit counts $D = 2h$, of the share of $D$-digit integers in $E$ is at least $(9/400)/(9/10) = 1/40$, stated as `1 / 40 ≤ Filter.liminf (fun h : ℕ => digitShare (2 * h)) Filter.atTop`. (Proved independently via Lemma 2.1 on the full shell; Theorem 1(d) already gives the larger bound $2/33$.)

### Section 3: Theorem 2(b) — 10-Band × 110-Residue Partition Floors & Lower Density `837/281941` (`Section3.lean`, `Section3CertEven.lean`, `Section3CertOdd.lean`, 7 theorems)

- **C18 (`theorem2_b_finite_even_16`):** Theorem 2(b) (finite even floor from $D = 16$): for every natural number $h \ge 8$ (every even digit count $D = 2h \ge 16$), `11275 / 100000 ≤ digitShare (2 * h)`.
- **C19 (`theorem2_b_finite_even_20`):** Theorem 2(b) (finite even floor from $D = 20$): for every natural number $h \ge 10$ (every even digit count $D = 2h \ge 20$), `11434 / 100000 ≤ digitShare (2 * h)`.
- **C20 (`theorem2_b_finite_odd_19`):** Theorem 2(b) (finite odd floor from $D = 19$): for every natural number $h \ge 9$ (every odd digit count $D = 2h + 1 \ge 19$), `1781 / 100000 ≤ digitShare (2 * h + 1)`.
- **C21 (`theorem2_b_even_liminf`):** Theorem 2(b) (even-shell $\liminf$): `11435 / 100000 ≤ Filter.liminf (fun h : ℕ => digitShare (2 * h)) Filter.atTop`.
- **C22 (`theorem2_b_odd_liminf`):** Theorem 2(b) (odd-shell $\liminf$): `1786 / 100000 ≤ Filter.liminf (fun h : ℕ => digitShare (2 * h + 1)) Filter.atTop`.
- **C23 (`theorem2_b_shell_floors_to_density`):** Theorem 2(b) (shell-floors-to-lower-density envelope): for all real numbers $e > 0$ and $o > 0$, if `e ≤ Filter.liminf (fun h : ℕ => digitShare (2 * h)) Filter.atTop` and `o ≤ Filter.liminf (fun h : ℕ => digitShare (2 * h + 1)) Filter.atTop`, then `min ((10 * e + o) / (11 * (10 - 9 * o))) ((10 * o + e) / (11 * (10 - 9 * e))) ≤ Filter.liminf (fun X : ℕ => (Ecount X : ℝ) / (X : ℝ)) Filter.atTop`.
- **C24 (`theorem2_b_lower_density`):** Theorem 2(b) (lower asymptotic density): the lower asymptotic density of $E$ is at least $837/281941$ (about $0.0029687$), stated as `837 / 281941 ≤ Filter.liminf (fun X : ℕ => (Ecount X : ℝ) / (X : ℝ)) Filter.atTop`.

---

## Scope Boundaries (Not Claimed by This Package; see `SquarePlusPalindromePositiveShare/BARRIERS.md`)

- **Open Conjecture (C1):** Whether the representable set $R = \{k^2 + P\}$ has positive lower asymptotic density remains open and is not claimed by this formalization.
- **Open Conjecture (C2):** Whether $s(D)$ converges along even $D$ and along odd $D$ to two distinct limits in $(0, 1)$ remains open and is not claimed by this formalization.
- **Empirical finite census ($D = 4, \dots, 9$):** Exact finite enumeration shares in the companion archive (`0.2668, 0.1022, 0.2718, 0.1328, 0.2934, 0.1390` rounded to four decimals) are computational census observations, not theorems of the companion write-up or consequences of Theorems 1–2(b).
