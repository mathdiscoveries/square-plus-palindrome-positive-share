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

- **J. Cilleruelo, F. Luca, L. Baxter**, *"Every positive integer is a sum of three palindromes"*, Math. Comp. 87 (2018), no. 314, 3023–3055 ([arXiv:1602.06208](https://arxiv.org/abs/1602.06208), [doi:10.1090/mcom/3221](https://doi.org/10.1090/mcom/3221)) — Background source establishing additive palindrome representations in every base g >= 5 (distinct from the companion paper).
- **J. H. Bai, J. Meleshko, S. Riasat, J. Shallit**, *"Quotients of Palindromic and Antipalindromic Numbers"* ([arXiv:2202.13694](https://arxiv.org/abs/2202.13694)) — Background source studying density bounds for palindromic number sets (distinct from the companion paper).
- **W. D. Banks**, *"Every natural number is the sum of forty-nine palindromes"*, Integers 16 (2016), Paper A3 ([arXiv:1508.04721](https://arxiv.org/abs/1508.04721)) — Background source proving that every natural number is the sum of forty-nine decimal palindromes (distinct from the companion paper).
- **OEIS Foundation Inc.**, *"Entry A002113: Palindromes in base 10"* ([oeis.org/A002113](https://oeis.org/A002113)) — Background reference sequence for base-10 palindromes (distinct from the companion paper).
- **A. Rajasekaran, J. Shallit, T. Smith**, *"Additive Number Theory via Automata Theory"*, Theory Comput. Syst. 64 (2020), no. 3, 542–567 ([doi:10.1007/s00224-019-09929-9](https://doi.org/10.1007/s00224-019-09929-9)) — Background source establishing automata-theoretic additive palindrome results, including sums of base-2, base-3, and base-4 palindromes (distinct from the companion paper).
- **H. Schmidt Jr.**, *"Palindromes: Density and Divisibility"*, Math. Mag. 61 (1988), no. 5, 297–300 ([doi:10.1080/0025570X.1988.11977395](https://doi.org/10.1080/0025570X.1988.11977395)) — Background source on density and divisibility of palindromes, including divisibility of even-length base-10 palindromes by 11 (verified from Crossref metadata and zbMATH review; full text unread; distinct from the companion paper).
- **A. Tuxanidy, D. Panario**, *"Infinitude of Palindromic Almost-Prime Numbers"*, Int. Math. Res. Not. IMRN 2024 (2024), no. 18, 12466–12503 ([arXiv:2307.16637](https://arxiv.org/abs/2307.16637), [doi:10.1093/imrn/rnae174](https://doi.org/10.1093/imrn/rnae174)) — Background source establishing equidistribution estimates for palindromes in residue classes and infinitude of palindromic almost-primes (distinct from the companion paper).
- **D. Zakharov**, *"Most integers are not a sum of two palindromes"*, Math. Proc. Cambridge Philos. Soc. 177 (2024), no. 2, 363–366 ([arXiv:2402.10808](https://arxiv.org/abs/2402.10808), [doi:10.1017/S0305004124000276](https://doi.org/10.1017/S0305004124000276)) — Background source proving that sums of two base-g palindromes have natural density zero (distinct from the companion paper).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Local Lean 4 kernel checks (`lake build`, `SquarePlusPalindromePositiveShare/Verify.lean`, and local specification comparisons recorded in `SquarePlusPalindromePositiveShare/receipt.json`) have been run; independent Palomar Comparator verification and automated editorial review take place in the Palomar submission pipeline after submission.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
