import Mathlib
import AbcConsequences

/-!
Consequences of the subexponential bound `log c ≤ C_ε · rad(abc)^ε`
(R. Zhang, Zenodo 10.5281/zenodo.24407807, declaration `AbcSubexp.subexp`).
The three definitions below are copied verbatim from that package's `Challenge.lean`;
each theorem takes `subexpStatement` as its hypothesis.
-/

namespace AbcTwoNinths

def radNat (n : Nat) : Nat :=
  ∏ p ∈ n.primeFactors, p

def TwoNinthsTriple (a b c : Nat) : Prop :=
  0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b

end AbcTwoNinths

namespace AbcSubexp

def subexpStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ a b c : ℕ, AbcTwoNinths.TwoNinthsTriple a b c →
    Real.log c ≤ C * (AbcTwoNinths.radNat (a * b * c) : ℝ) ^ ε

end AbcSubexp

namespace SubexpConsequences

open AbcTwoNinths AbcSubexp

/-- Four-form bound: `log (v²) ≤ C_ε · rad(u·v·(v−u)·(v+u))^ε` for coprime `0 < u < v`. -/
theorem four_form_log_bound (h : subexpStatement) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : ℕ, 0 < u → u < v → u.Coprime v →
      Real.log ((v ^ 2 : ℕ) : ℝ) ≤ C * (radNat (u * v * (v - u) * (v + u)) : ℝ) ^ ε := by
  obtain ⟨C, hC, hb⟩ := h ε hε
  refine ⟨C, hC, fun u v hu huv hc => ?_⟩
  have hle : u ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left huv.le 2
  have hcop : (u ^ 2).Coprime (v ^ 2 - u ^ 2) := by
    have : (u ^ 2).Coprime (v ^ 2 - u ^ 2 + u ^ 2) := by
      rw [Nat.sub_add_cancel hle]; exact Nat.Coprime.pow 2 2 hc
    exact Nat.coprime_add_self_right.1 this
  have hpos : 0 < v ^ 2 - u ^ 2 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left huv (by norm_num))
  have h1 := hb (u ^ 2) (v ^ 2 - u ^ 2) (v ^ 2)
    ⟨by positivity, hpos, Nat.add_sub_cancel' hle, hcop⟩
  have hr : radNat (u ^ 2 * (v ^ 2 - u ^ 2) * v ^ 2) = radNat (u * v * (v - u) * (v + u)) := by
    unfold radNat; rw [AbcConsequences.primeFactors_four u v hu huv]
  rw [hr] at h1; exact h1

/-- Consecutive integers with all primes in a finite set `S`:
`log (m+1) ≤ C_ε · (∏ S)^ε`. -/
theorem smooth_pair_log_bound (h : subexpStatement) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (S : Finset ℕ), 0 < m → (∀ p ∈ S, 0 < p) →
      (m * (m + 1)).primeFactors ⊆ S →
      Real.log ((m + 1 : ℕ) : ℝ) ≤ C * ((∏ p ∈ S, p : ℕ) : ℝ) ^ ε := by
  obtain ⟨C, hC, hb⟩ := h ε hε
  refine ⟨C, hC, fun m S hm hSpos hS => ?_⟩
  have h1 := hb m 1 (m + 1) ⟨hm, one_pos, rfl, Nat.coprime_one_right m⟩
  have hr : radNat (m * 1 * (m + 1)) ≤ ∏ p ∈ S, p := by
    rw [mul_one]
    exact Nat.le_of_dvd (Finset.prod_pos hSpos) (Finset.prod_dvd_prod_of_subset _ _ _ hS)
  refine h1.trans ?_
  gcongr

end SubexpConsequences

#print axioms SubexpConsequences.four_form_log_bound
#print axioms SubexpConsequences.smooth_pair_log_bound
