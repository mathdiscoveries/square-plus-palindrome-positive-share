# A positive share of the integers is not a square plus a palindrome

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/square-plus-palindrome-positive-share
- **Repository:** https://github.com/mathdiscoveries/square-plus-palindrome-positive-share
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **J. Cilleruelo, F. Luca, and L. Baxter** (2018), *"Every positive integer is a sum of three palindromes"* (`https://doi.org/10.1090/mcom/3221`) (`arXiv:1602.06208`) — Background source establishing additive palindrome representations in every base g >= 5 (distinct from the companion paper).
- **J. H. Bai, J. Meleshko, S. Riasat, and J. Shallit** (2022), *"Quotients of Palindromic and Antipalindromic Numbers"* (`https://arxiv.org/abs/2202.13694`) (`arXiv:2202.13694`) — Background source studying density bounds for palindromic number sets (distinct from the companion paper).
- **W. D. Banks** (2016), *"Every natural number is the sum of forty-nine palindromes"* (`https://arxiv.org/abs/1508.04721`) (`arXiv:1508.04721`) — Background source proving that every natural number is the sum of forty-nine decimal palindromes (distinct from the companion paper).
- **OEIS Foundation Inc.**, *"Entry A002113: Palindromes in base 10"* (`https://oeis.org/A002113`) — Background reference sequence for base-10 palindromes (distinct from the companion paper).
- **A. Rajasekaran, J. Shallit, and T. Smith** (2020), *"Additive Number Theory via Automata Theory"* (`https://doi.org/10.1007/s00224-019-09929-9`) — Background source establishing automata-theoretic additive palindrome results, including sums of base-2, base-3, and base-4 palindromes (distinct from the companion paper).
- **Harvey Schmidt Jr.** (1988), *"Palindromes: Density and Divisibility"* (`https://doi.org/10.1080/0025570X.1988.11977395`) — C01 (`lemma1_1_even_pal_dvd_11`) independently proves the divisibility of even-length base-10 palindromes by 11 via Mathlib `Nat.eleven_dvd_of_palindrome`; the paper also treats density and divisibility of palindromes (verified from Crossref metadata and zbMATH review; full text unread; distinct from the companion paper).
- **A. Tuxanidy and D. Panario** (2024), *"Infinitude of Palindromic Almost-Prime Numbers"* (`https://doi.org/10.1093/imrn/rnae174`) (`arXiv:2307.16637`) — Background source establishing equidistribution estimates for palindromes in residue classes and infinitude of palindromic almost-primes (distinct from the companion paper).
- **D. Zakharov** (2024), *"Most integers are not a sum of two palindromes"* (`https://doi.org/10.1017/S0305004124000276`) (`arXiv:2402.10808`) — Background source proving that sums of two base-g palindromes have natural density zero (distinct from the companion paper).
- **Markus Sigg**, *"On a conjecture of John Hoffman regarding sums of palindromic numbers"* (`arXiv:1510.07507`) — Background prior-work reference surfaced in litsearch.
- **Aayush Rajasekaran, Jeffrey Shallit, and Tim Smith**, *"Sums of Palindromes: an Approach via Automata"* (`arXiv:1706.10206`) — Background prior-work reference surfaced in litsearch.
- Carlo Sanna, "Additive bases and Niven numbers" ([arXiv:2101.07593](https://arxiv.org/abs/2101.07593)).
- Artyom Radomskii, "Generalization of Romanoff's theorem" ([arXiv:2211.10741](https://arxiv.org/abs/2211.10741)).
- Yuchen Ding, Yu-Chen Sun, Li-Yuan Wang, Yutong Xia, "A note on additive complements of the squares" ([arXiv:2211.16810](https://arxiv.org/abs/2211.16810)).
- Yuchen Ding, Wenguang Zhai, "A generalization of the Romanoff theorem" ([arXiv:2401.15892](https://arxiv.org/abs/2401.15892)).
- Yuchen Ding, Ben Krause, Csaba Sándor, Yu-Chen Sun, Zihan Zhang, "Cross representations of additive complements of $r$-th powers" ([arXiv:2512.15407](https://arxiv.org/abs/2512.15407)).
- Aleksandr Tuxanidy, "Distribution of square-free palindromes" ([arXiv:2603.02549](https://arxiv.org/abs/2603.02549)).
- Michael Harm, Daniel R. Johnston, "The reverse Goldbach problem and a refined Zsiflaw--Legeis theorem" ([arXiv:2605.21876](https://arxiv.org/abs/2605.21876)).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Local Lean 4 kernel checks (`lake build`, `SquarePlusPalindromePositiveShare/Verify.lean`, and local specification comparisons recorded in `SquarePlusPalindromePositiveShare/receipt.json`) have been run; independent Palomar Comparator verification and automated editorial review take place in the Palomar submission pipeline after submission.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
