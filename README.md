# abc-consequences-lean

Lean 4 corollaries of two published abc statements, and an exhaustive computer check of
`2c ≤ rad(abc)²` for `c ≤ 10^15`.

Nothing here proves the abc conjecture. Each Lean theorem takes one of the two statements below
as its hypothesis and derives a consequence; the axioms used are `propext`, `Classical.choice`
and `Quot.sound` only.

## The two hypotheses

**(A) The abc inequality with an explicit constant.** L. Alpöge's statements package of
7 December 2026 contains the file `AbcInequalityRationals.lean`, which states: for every `n` and all
coprime positive `a + b = c`,

    c ≤ K_n · rad(abc)^(1 + 1/(n+1)),     K_n = 2^2^2^(12n + 90).

In that package the file ends in `sorry`. Lean proofs of the package's statements were received by
A. Sutherland on 12 December 2026 and are published in a readable edition at
[AndrewVSutherland/alpoge-anon-claude](https://github.com/AndrewVSutherland/alpoge-anon-claude); his
[verification page](https://math.mit.edu/~drew/alpoge-anon-claude/) (updated 16 December 2026) lists
`AbcInequalityRationals.Statement` as passing every check. The theorems in this repository still take
the statement as a hypothesis; they do not import that proof. `AbcStatementDefs.lean` restates the
file's four definitions under the same names.

**(B) The subexponential bound.** R. Zhang, Zenodo
[10.5281/zenodo.24407807](https://doi.org/10.5281/zenodo.24407807): for every `ε > 0` there is
`C_ε` with `log c ≤ C_ε · rad(abc)^ε`, with a Lean formalization by its author.
`SubexpConsequences.lean` copies the three definitions of that package's statement.

## Lean theorems

| File | Theorem | Hypothesis | Statement |
|---|---|---|---|
| `AbcConsequences.lean` | `four_form_bound` | A | coprime `0 < u < v`: `v² ≤ K_n · rad(u·v·(v−u)·(v+u))^(1+1/(n+1))` |
| `AbcConsequences.lean` | `smooth_pair_bound` | A | all primes of `m(m+1)` in a finite set `S`: `m + 1 ≤ K_n · (∏S)^(1+1/(n+1))` |
| `AbcConstant.lean` | `const_ge_half` | none | a constant `K` with `c ≤ K · rad(abc)²` for all triples satisfies `K ≥ 1/2` (triple 1 + 1 = 2) |
| `AbcConstant.lean` | `sharp_two` | A | `2c ≤ rad(abc)²` whenever `rad(abc) ≥ 4 · (2^2^2^102)²` |
| `AbcConstant.lean` | `threshold` | A | `K_n ≤ rad(abc)^δ` implies `c ≤ rad(abc)^(δ + 1 + 1/(n+1))` |
| `SubexpConsequences.lean` | `four_form_log_bound` | B | coprime `0 < u < v`: `log(v²) ≤ C_ε · rad(u·v·(v−u)·(v+u))^ε` |
| `SubexpConsequences.lean` | `smooth_pair_log_bound` | B | all primes of `m(m+1)` in `S`: `log(m+1) ≤ C_ε · (∏S)^ε` |

So under (A) the inequality `c ≤ K · rad(abc)²` holds with the constant `1/2` for all triples of
large radical, and `1/2` cannot be lowered.

## Computer check: 2c ≤ rad(abc)² for c ≤ 10^15

`search/big.c` enumerates every coprime triple `a + b = c` with `c ≤ X` and `rad(abc)² < Q·c`.
With `Q = 2` and `X = 10^15` it finds none: `2c ≤ rad(abc)²` holds for every triple with
`c ≤ 10^15`. (Equality holds only for 1 + 1 = 2, which the strict search does not list.)

Method. Let `r1 ≤ r2 ≤ r3` be the radicals of the three numbers and `u, m` the numbers carrying
`r1, r2`. Then `c ≤ 2·max(u, m)`, so `rad(abc)² < Q·c` forces `(r1·r2²)² < 2Q·max(u, m)`. The program
lists all numbers up to `X` with radical below `(2QX)^(1/4)`, runs over all such pairs `(u, m)`, and
tests the third number `u + m` or `|u − m|` by trial division. No sieve up to `X` is needed.

Checks of the program:

- `Q = 8` and `Q = 200` at `X = 5000`: 3 and 57 triples, the same as a direct search over all pairs.
- `search/check.c` is a separate sieve-based search; it agrees up to `10^9`.
- `search/logs/1e15/` holds the output of the twelve shards at `X = 10^15`.

The ABC@home project tabulated the triples with `rad(abc) < c` up to `10^18`; a triple with
`rad(abc)² < 2c` and `c > 2` would be among them, so that range is covered by its tables. The run
here is independent and uses a different method.

Beyond those tables and below the threshold of `sharp_two` nothing here proves `2c ≤ rad(abc)²`.

## Paper

`paper/prime_power_congruences.pdf` — J. C. Kerr, *Integer sequences preserving prime-power congruences
with loss one*. If `p^k | n − m` implies `p^(k−1) | f(n) − f(m)` for all primes `p` and all `k`, and
`|f(n)| ≤ C·e^(c√n)` with `c < 2/3`, then `f` is a polynomial. The proof is on paper, not in Lean;
`paper/check.py` runs the numerical checks listed in the note.

## Build

    lake exe cache get && lake build          # Lean 4.35.0, Mathlib v4.35.0
    cc -O2 -o big search/big.c -lm
    for i in $(seq 0 11); do ./big 1000000000000000 2 $i 12 & done; wait

## Feedback

- If you know an earlier statement, proof or formalization of a result here, please [open an issue](https://github.com/QuantQJ/abc-consequences-lean/issues/new) with the reference.
- Reports of an error, a gap in a proof, or a statement that does not say what this README claims are welcome the same way.

## Licence

Apache-2.0. The Lean proofs and the search program were written with Claude (Anthropic).
