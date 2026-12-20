import Mathlib

/-!
The abc inequality over the rationals, in the form of the file `AbcInequalityRationals.lean` of
L. Alpöge's statements package of 7 December 2026.  The four definitions below restate that file's
definitions under the same names and namespace.  In that package the file ends with
`theorem statement : Statement := sorry`.  A Lean proof of `AbcInequalityRationals.Statement` has since been
published (github.com/AndrewVSutherland/alpoge-anon-claude) and passes A. Sutherland's independent checks
(math.mit.edu/~drew/alpoge-anon-claude, page of 16 December 2026).  Nothing here asserts the inequality or
imports that proof: the other files take `AbcInequality` as a hypothesis.
-/

set_option autoImplicit false

namespace AbcInequalityRationals

namespace AbcStatement

def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def AbcInequality : Prop :=
  ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

end AbcStatement

end AbcInequalityRationals
