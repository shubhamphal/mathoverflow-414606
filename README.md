# mathoverflow-414606

Lean 4 and Mathlib formalization resolving [MathOverflow question 414606](https://mathoverflow.net/questions/414606) (*Yamanouchi ribbon tableaux?*, posed by eti902 on January 25, 2022) in the negative across all five canonical reading orders on semistandard `n`-ribbon tableaux, paired with the sharp positive classification.

## Summary

For an integer `n >= 1` and an empty-`n`-core partition `lambda` with `n`-quotient `(lambda^(0), ..., lambda^(n-1))`, the Stanton-White generating function of semistandard `n`-ribbon tableaux of shape `lambda` equals `s_{lambda^(0)} ... s_{lambda^(n-1)} = sum_gamma c_{lambda^*}^gamma s_gamma`. We study the Yamanouchi ribbon-tableau counts `Y_n^M(lambda, gamma)` (`yamanouchiCard`) across all five canonical reading orders `M in {colTail, colHead, rowHead, rowTail, diag}` (`ReadingMode`, including the Carre-Leclerc and Lascoux-Leclerc-Thibon column-tail reading).

- **Nakayama abacus and Stanton-White product theory** (`schur_expansion_unique`, `nakayama_abacus_core_quotient`, `empty_core_quotient_bijection`, `horiz_ribbon_strip_unique_and_top_boundary`, `stanton_white_horiz_strip_iff`, `stanton_white_schur_product`): empty `n`-core and `n`-quotient bijection, canonical uniqueness of horizontal `n`-ribbon strips, and Schur-product factorization of the ribbon-tableau generating polynomial.
- **Sharp five-regime positive theorem** (`yamanouchi_length_one_eq`, `yamanouchi_single_row_eq`, `yamanouchi_submax_hook_eq`, `yamanouchi_single_col_eq`, `yamanouchi_le_three_ribbons_eq`, `yamanouchi_two_one_row_runners_eq`): `Y_n^M(lambda, gamma) = c_{lambda^*}^gamma` across all five modes whenever at most one quotient runner is nonempty (including all `n = 1`), `gamma in {(k), (k - 1, 1), (1^k)}`, `|lambda| <= 3n`, or at most two runners are nonempty and each is a single row.
- **Disproof of MathOverflow 414606 and sharp minimal failure weight `4n`** (`mathoverflow_414606_disproof`, `sharp_minimal_failure_weight_all_modes`, `minimal_col_counterexample_all_ge_three`, `minimal_row_counterexample_all_ge_three`, `domino_row_and_diag_counterexample`, `row_and_diag_universal_iff_eq_one`): for every `n >= 3`, every reading order fails already at `|lambda| = 4n` on `lambda_n = (2n - 2, n + 1, n + 1)` and its conjugate `lambda_n'` at `gamma = (2, 2)` (starting at `n = 3`, `lambda_3 = (4, 4, 4)`, `gamma = (2, 2)`, where `Y_3^{colTail} = 0 != 1 = c`); for `M in {rowHead, rowTail, diag}`, universality fails already at `n = 2` on `(4, 4, 4)` at `(3, 3)` and holds iff `n = 1`.
- **Unbounded extinction, quadratic explosion, and simultaneous rectangular counterexamples** (`unbounded_col_extinction_all_ge_three`, `rectangle_simultaneous_failure_and_overcount`): for all `n >= 3` and `m >= 1`, `((m + 1)n - 2, mn + 1, mn + 1)` at `(2m, m + 1)` has `c = m` versus `(0, 0, 0, m, floor(m(m + 7)/6))`; for all `n >= 3` and `m >= 2`, the single rectangle `(mn, mn, mn)` at `(2m - 1, m + 1)` refutes all five modes simultaneously with `c = m - 1` versus `(0, 0, 0, m, floor(m(m + 7)/6) - 1)` among `C(m + 3, 2) - 3` tableaux.

All 20 exported theorems in `Mathoverflow414606.lean` contain no `sorry`, `decide`, `native_decide`, or custom axioms and depend only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Repository Layout

- `Mathoverflow414606.lean` -- self-contained Lean 4 development (29 definitions, 20 exported theorems).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- statement/solution interface for [`leanprover/comparator`](https://github.com/leanprover/comparator).
- `paper/mathoverflow_414606.tex`, `paper/mathoverflow_414606.pdf` -- companion AMS LaTeX paper (25 pages).
- `formalization.yaml` -- [Palomar Registry](https://submit.palomar-registry.org/) `v0.4` metadata.

## Build and Verification

```sh
lake exe cache get
lake build
./scripts/check-lean-sources.py Mathoverflow414606.lean Challenge.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind). Released under the Apache License 2.0 (`LICENSE`).
