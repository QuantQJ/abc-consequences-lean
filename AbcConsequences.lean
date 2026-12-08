import Mathlib
import AbcStatementDefs

/-!
Consequences of the abc inequality in the form of the statement file
`AbcInequalityRationals.lean` (statements package of 7 December 2026).
Every theorem takes `AbcInequality` as a hypothesis and uses nothing else.
-/

open AbcInequalityRationals.AbcStatement

namespace AbcConsequences

/-- The constant of the statement file for `ε = 1/(n+1)`. -/
noncomputable def K (n : ℕ) : ℝ := (tower 3 (12 * n + 90) : ℕ)

theorem naturalRadical_le_of_subset {m : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, 0 < p)
    (h : m.primeFactors ⊆ S) : naturalRadical m ≤ ∏ p ∈ S, p :=
  Nat.le_of_dvd (Finset.prod_pos hS) (Finset.prod_dvd_prod_of_subset _ _ _ h)

/-- Consecutive integers `m, m+1` whose primes all lie in a finite set `S`:
`m + 1 ≤ K_n · (∏ S)^(1 + 1/(n+1))`. -/
theorem smooth_pair_bound (h : AbcInequality) (n m : ℕ) (hm : 0 < m) (S : Finset ℕ)
    (hSpos : ∀ p ∈ S, 0 < p) (hS : (m * (m + 1)).primeFactors ⊆ S) :
    ((m + 1 : ℕ) : ℝ) ≤ K n * ((∏ p ∈ S, p : ℕ) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) := by
  have h1 := h n m 1 (m + 1) hm one_pos (Nat.coprime_one_right m) rfl
  have hr : naturalRadical (m * 1 * (m + 1)) ≤ ∏ p ∈ S, p := by
    rw [mul_one]; exact naturalRadical_le_of_subset hSpos hS
  refine h1.trans ?_
  unfold K
  gcongr

theorem primeFactors_four (u v : ℕ) (hu : 0 < u) (huv : u < v) :
    (u ^ 2 * (v ^ 2 - u ^ 2) * v ^ 2).primeFactors
      = (u * v * (v - u) * (v + u)).primeFactors := by
  have h1 : u ≠ 0 := by omega
  have h2 : v ≠ 0 := by omega
  have h3 : v - u ≠ 0 := by omega
  have h4 : v + u ≠ 0 := by omega
  rw [Nat.sq_sub_sq v u]
  ext p
  simp only [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, -⟩
    refine ⟨hp, ?_, by positivity⟩
    rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
    · rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hp.dvd_of_dvd_pow hd) _) _) _
      · rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
        · exact Dvd.dvd.mul_left hd _
        · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hd _) _
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (hp.dvd_of_dvd_pow hd) _) _) _
  · rintro ⟨hp, hd, -⟩
    refine ⟨hp, ?_, by positivity⟩
    rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
    · rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
      · rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
        · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_pow hd two_ne_zero) _) _
        · exact Dvd.dvd.mul_left (dvd_pow hd two_ne_zero) _
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Dvd.dvd.mul_left hd _) _) _
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Dvd.dvd.mul_right hd _) _) _

/-- Four-form bound: for coprime `0 < u < v`,
`v² ≤ K_n · rad(u·v·(v−u)·(v+u))^(1 + 1/(n+1))`. -/
theorem four_form_bound (h : AbcInequality) (n u v : ℕ) (hu : 0 < u) (huv : u < v)
    (hc : u.Coprime v) :
    ((v ^ 2 : ℕ) : ℝ)
      ≤ K n * (naturalRadical (u * v * (v - u) * (v + u)) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) := by
  have hle : u ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left huv.le 2
  have hcop : (u ^ 2).Coprime (v ^ 2 - u ^ 2) := by
    have : (u ^ 2).Coprime (v ^ 2 - u ^ 2 + u ^ 2) := by
      rw [Nat.sub_add_cancel hle]; exact Nat.Coprime.pow 2 2 hc
    exact Nat.coprime_add_self_right.1 this
  have hpos : 0 < v ^ 2 - u ^ 2 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left huv (by norm_num))
  have h1 := h n (u ^ 2) (v ^ 2 - u ^ 2) (v ^ 2) (by positivity) hpos hcop
    (Nat.add_sub_cancel' hle)
  have hr : naturalRadical (u ^ 2 * (v ^ 2 - u ^ 2) * v ^ 2)
      = naturalRadical (u * v * (v - u) * (v + u)) := by
    unfold naturalRadical; rw [primeFactors_four u v hu huv]
  rw [hr] at h1; exact h1

end AbcConsequences

#print axioms AbcConsequences.smooth_pair_bound
#print axioms AbcConsequences.four_form_bound
