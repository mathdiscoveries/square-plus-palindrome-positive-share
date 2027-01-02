# Integers not representable as a square plus a palindrome

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/square-plus-palindrome-positive-share
- **Repository:** https://github.com/mathdiscoveries/square-plus-palindrome-positive-share
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Versions

`CITATION.cff` gives `v1.0.0`, the number of the release to cite. The `version = "0.1.0"` in `lakefile.toml` numbers the Lake package and is not the number of a release.

## Prior Work and Antecedents

- **J. Cilleruelo, F. Luca, and L. Baxter** (2018), *"Every positive integer is a sum of three palindromes"* (`https://doi.org/10.1090/mcom/3221`) (`arXiv:1602.06208`) — Background source establishing additive palindrome representations in every base g >= 5 (distinct from the companion paper). Read: the abstract, and the theorem on sums of two palindromes with its proof.
- **J. H. Bai, J. Meleshko, S. Riasat, and J. Shallit** (2022), *"Quotients of Palindromic and Antipalindromic Numbers"* (`https://arxiv.org/abs/2202.13694`) (`arXiv:2202.13694`) — Background source studying density bounds for palindromic number sets (distinct from the companion paper). Read: the abstract, and the theorem and corollary on the density of the unrepresentable integers.
- **W. D. Banks** (2016), *"Every natural number is the sum of forty-nine palindromes"* (`https://arxiv.org/abs/1508.04721`) (`arXiv:1508.04721`) — Background source proving that every natural number is the sum of forty-nine decimal palindromes (distinct from the companion paper). Abstract read; full text unread.
- **OEIS Foundation Inc.**, *"Entry A002113: Palindromes in base 10"* (`https://oeis.org/A002113`) — Background reference sequence for base-10 palindromes (distinct from the companion paper). Entry read.
- **A. Rajasekaran, J. Shallit, and T. Smith** (2020), *"Additive Number Theory via Automata Theory"* (`https://doi.org/10.1007/s00224-019-09929-9`) — Background source establishing automata-theoretic additive palindrome results, including sums of base-2, base-3, and base-4 palindromes (distinct from the companion paper). Journal abstract read; full text unread.
- **Harvey Schmidt Jr.** (1988), *"Palindromes: Density and Divisibility"* (`https://doi.org/10.1080/0025570X.1988.11977395`) — C01 (`lemma1_1_even_pal_dvd_11`) independently proves the divisibility of even-length base-10 palindromes by 11 via Mathlib `Nat.eleven_dvd_of_palindrome`; the paper also treats density and divisibility of palindromes (verified from Crossref metadata and zbMATH review; full text unread; distinct from the companion paper).
- **A. Tuxanidy and D. Panario** (2024), *"Infinitude of Palindromic Almost-Prime Numbers"* (`https://doi.org/10.1093/imrn/rnae174`) (`arXiv:2307.16637`) — C01 (`lemma1_1_even_pal_dvd_11`) independently proves, via Mathlib `Nat.eleven_dvd_of_palindrome`, the base-10 case of a fact stated in this paper: every base-b palindrome with an even number of digits is divisible by b + 1. The paper's main results are equidistribution estimates for palindromes in residue classes and the infinitude of palindromic almost-primes (distinct from the companion paper). Read: the abstract and the introduction's setup, where the fact stands; not read in full.
- **D. Zakharov** (2024), *"Most integers are not a sum of two palindromes"* (`https://doi.org/10.1017/S0305004124000276`) (`arXiv:2402.10808`) — Background source proving that sums of two base-g palindromes have natural density zero (distinct from the companion paper). Full text read.
- **Markus Sigg**, *"On a conjecture of John Hoffman regarding sums of palindromic numbers"* (`arXiv:1510.07507`) — Background source disproving the conjecture that every sufficiently large n is a sum of three palindromes, one of which can be the largest or second largest palindrome not exceeding n. Abstract read; full text unread.
- **Aayush Rajasekaran, Jeffrey Shallit, and Tim Smith**, *"Sums of Palindromes: an Approach via Automata"* (`arXiv:1706.10206`) — Background source proving that every natural number is a sum of at most four base-2 palindromes, with similar results for bases 3 and 4. Abstract read; full text unread.
- Carlo Sanna, "Additive bases and Niven numbers" ([arXiv:2101.07593](https://arxiv.org/abs/2101.07593)) — Background source proving, under Hooley's Riemann Hypothesis, that the base-g Niven numbers form an additive basis. Abstract read; full text unread.
- Artyom Radomskii, "Generalization of Romanoff's theorem" ([arXiv:2211.10741](https://arxiv.org/abs/2211.10741)) — Background source counting the integers that are a prime plus an exponential value, a question of the type Romanoff studied. Abstract read; full text unread.
- Yuchen Ding, Yu-Chen Sun, Li-Yuan Wang, Yutong Xia, "A note on additive complements of the squares" ([arXiv:2211.16810](https://arxiv.org/abs/2211.16810)) — Background source bounding from below the summed representation counts of additive complements of the squares. Abstract read; full text unread.
- Yuchen Ding, Wenguang Zhai, "A generalization of the Romanoff theorem" ([arXiv:2401.15892](https://arxiv.org/abs/2401.15892)) — Background source on the positive lower density of the odd integers that are a prime plus powers of 2 with exponents floor(k^r). Abstract read; full text unread.
- Yuchen Ding, Ben Krause, Csaba Sándor, Yu-Chen Sun, Zihan Zhang, "Cross representations of additive complements of $r$-th powers" ([arXiv:2512.15407](https://arxiv.org/abs/2512.15407)) — Background source bounding from below the summed representation counts of additive complements of the r-th powers. Abstract read; full text unread.
- Aleksandr Tuxanidy, "Distribution of square-free palindromes" ([arXiv:2603.02549](https://arxiv.org/abs/2603.02549)) — Background source establishing an exponent of distribution 1/16 for square-free palindromes. Abstract read; full text unread.
- Michael Harm, Daniel R. Johnston, "The reverse Goldbach problem and a refined Zsiflaw--Legeis theorem" ([arXiv:2605.21876](https://arxiv.org/abs/2605.21876)) — Background source on sums of primes, reversed primes and square-free numbers. Abstract read; full text unread.

## Related Formalization

- **Mathlib**, [`Nat.eleven_dvd_of_palindrome`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Nat/Digits/Div.lean) in `Mathlib/Data/Nat/Digits/Div.lean`, at the revision pinned in `lake-manifest.json` (`v4.35.0`). It already proves that a natural number whose base-10 digit list is a palindrome of even length is divisible by 11. The library proof of the compared statement `lemma1_1_even_pal_dvd_11` applies it directly.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Local Lean 4 kernel checks (`lake build`, `SquarePlusPalindromePositiveShare/Verify.lean`, and local specification comparisons recorded in `SquarePlusPalindromePositiveShare/receipt.json`) have been run; independent Palomar Comparator verification and automated editorial review take place in the Palomar submission pipeline after submission.

Note: `READER_CHECKSUMS.json` lists shipped files whose bytes differ from the audited source file: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source. Where there is a folder `paper/`, its own `README.md` names the files there that are copies.
