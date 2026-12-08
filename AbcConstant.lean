import Mathlib
import AbcStatementDefs

/-!
The constant for exponent 2, deduced from the abc inequality of the statement file
`AbcInequalityRationals.lean` (7 December 2026).

* `const_ge_half`: no constant below 1/2 works for exponent 2 (triple 1 + 1 = 2).
* `sharp_two`: the abc inequality gives `2 * c ≤ rad(abc)^2`, constant exactly 1/2,
  for every triple with `rad(abc) ≥ 4 * (tower 3 102)^2`.
* `threshold`: general form, for every exponent `1 + 1/(n+1) + δ`, with constant 1.
-/

open AbcInequalityRationals.AbcStatement

namespace AbcConstant

theorem naturalRadical_pos (m : ℕ) : 0 < naturalRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

/-- Any constant that works for exponent `1 + 1 = 2` is at least `1/2`. -/
theorem const_ge_half (K : ℝ) (h : NaturalInequalityAt 1 K) : 1 / 2 ≤ K := by
  have h1 := h 1 1 2 one_pos one_pos (Nat.coprime_one_right 1) rfl
  have hr : naturalRadical (1 * 1 * 2) = 2 := by
    simp [naturalRadical, Nat.Prime.primeFactors Nat.prime_two]
  rw [hr] at h1
  have h4 : ((2 : ℕ) : ℝ) ^ ((1 : ℝ) + 1) = 4 := by
    rw [show ((1 : ℝ) + 1) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  rw [h4] at h1
  norm_num at h1
  linarith

/-- General threshold form with constant 1. -/
theorem threshold (h : AbcInequality) (n a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hc : a + b = c) (δ : ℝ)
    (hK : ((tower 3 (12 * n + 90) : ℕ) : ℝ) ≤ (naturalRadical (a * b * c) : ℝ) ^ δ) :
    (c : ℝ) ≤ (naturalRadical (a * b * c) : ℝ) ^ (δ + (1 + 1 / ((n : ℝ) + 1))) := by
  have hRpos : (0 : ℝ) < naturalRadical (a * b * c) := by exact_mod_cast naturalRadical_pos _
  have h1 := h n a b c ha hb hab hc
  rw [Real.rpow_add hRpos]
  exact h1.trans (mul_le_mul_of_nonneg_right hK (by positivity))

theorem aux (T R c : ℕ) (hRpos : 0 < R) (h1 : (c : ℝ) ≤ (T : ℝ) * (R : ℝ) ^ ((3 : ℝ) / 2))
    (hR : 4 * T ^ 2 ≤ R) : 2 * c ≤ R ^ 2 := by
  have hRp : (0 : ℝ) < R := by exact_mod_cast hRpos
  have hRr : ((2 : ℝ) * T) ^ 2 ≤ (R : ℝ) := by
    have : ((4 * T ^ 2 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    push_cast at this
    nlinarith [this]
  have hK : (2 : ℝ) * T ≤ (R : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    calc (2 : ℝ) * T = Real.sqrt (((2 : ℝ) * T) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (R : ℝ) := Real.sqrt_le_sqrt hRr
  have hfin : (2 : ℝ) * c ≤ (R : ℝ) ^ (2 : ℕ) := by
    calc (2 : ℝ) * c ≤ 2 * ((T : ℝ) * (R : ℝ) ^ ((3 : ℝ) / 2)) := by gcongr
      _ = (2 * (T : ℝ)) * (R : ℝ) ^ ((3 : ℝ) / 2) := by ring
      _ ≤ (R : ℝ) ^ ((1 : ℝ) / 2) * (R : ℝ) ^ ((3 : ℝ) / 2) := by gcongr
      _ = (R : ℝ) ^ (2 : ℕ) := by
          rw [← Real.rpow_add hRp, ← Real.rpow_natCast]; norm_num
  exact_mod_cast hfin

/-- Exponent 2 with the sharp constant 1/2 beyond an explicit threshold. -/
theorem sharp_two (h : AbcInequality) (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hc : a + b = c)
    (hR : 4 * (tower 3 102) ^ 2 ≤ naturalRadical (a * b * c)) :
    2 * c ≤ naturalRadical (a * b * c) ^ 2 := by
  have h1 := h 1 a b c ha hb hab hc
  have e1 : (1 : ℝ) + 1 / (((1 : ℕ) : ℝ) + 1) = 3 / 2 := by norm_num
  have e2 : 12 * 1 + 90 = 102 := by norm_num
  rw [e1, e2] at h1
  exact aux _ _ _ (naturalRadical_pos _) h1 hR

end AbcConstant

#print axioms AbcConstant.const_ge_half
#print axioms AbcConstant.threshold
#print axioms AbcConstant.sharp_two
