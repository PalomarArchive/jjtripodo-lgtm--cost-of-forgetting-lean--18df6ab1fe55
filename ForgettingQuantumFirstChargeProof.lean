module

public import ForgettingQuantumFiniteHessianProof
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.FieldSimp

@[expose] public section

open Set
open scoped BigOperators

namespace ForgettingQuantum
namespace FirstChargeProof
open KLPrimitiveProof ScalarComparisonProof ScalarPrimitivesProof FiniteHessianProof

noncomputable def signedUnit (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

theorem signedUnit_mul (t : ℝ) : signedUnit t*t = |t| := by
  by_cases h : 0 ≤ t
  · simp [signedUnit, h, abs_of_nonneg h]
  · simp [signedUnit, h, abs_of_neg (lt_of_not_ge h)]

theorem signedUnit_sq (t : ℝ) : (signedUnit t)^2 = 1 := by
  by_cases h : 0 ≤ t <;> simp [signedUnit, h, pow_two]

/-- No probability assumptions are needed in this algebraic rewrite. -/
theorem chargeSlopeAlgebra {s u t m₂ : ℝ} (hs : 0 < s) (hr : 0 < r s u) :
    (1-u)*(2*(signedUnit t/(s*r s u))*t -
        (signedUnit t/(s*r s u))^2*(m₂-(u*t)^2)) =
      (2*|t|/s)*((1-u)/r s u) - (m₂/s^2)*((1-u)/(r s u)^2) +
        (t^2/s^2)*((1-u)*u^2/(r s u)^2) := by
  have hl : (signedUnit t/(s*r s u))*t = |t|/(s*r s u) := by
    rw [div_mul_eq_mul_div, signedUnit_mul]
  have hsq : (signedUnit t/(s*r s u))^2 = 1/(s^2*(r s u)^2) := by
    rw [div_pow, signedUnit_sq, mul_pow]
  have he : 2*(signedUnit t/(s*r s u))*t =
      2*((signedUnit t/(s*r s u))*t) := by ring
  rw [he,hl,hsq]
  field_simp [hs.ne',hr.ne'] ; ring

theorem sum_kernel_charge {ι : Type*} (S : Finset ι) (p q b : ι → ℝ) (s u t : ℝ)
    (hs : 0 < s) (hs' : s < 1) (hu : u ∈ Ioo (0:ℝ) 1)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hq : ∀ i ∈ S, 0 ≤ q i)
    (hsupp : ∀ i ∈ S, q i = 0 → p i = 0)
    (hpm : (∑ i ∈ S, p i) = 1) (hqm : (∑ i ∈ S, q i) = 1)
    (hbp : (∑ i ∈ S, p i*b i) = t) (hbq : (∑ i ∈ S, q i*b i) = 0) :
    (2*|t|/s)*((1-u)/r s u) -
        ((∑ i ∈ S, weight (p i) (q i) u*(b i)^2)/s^2)*((1-u)/(r s u)^2) +
        (t^2/s^2)*((1-u)*u^2/(r s u)^2) ≤
      ∑ i ∈ S, kernel (p i) (q i) u := by
  have hr := (denominator_pos hs hs' ⟨hu.1.le,hu.2.le⟩).2.2
  rw [← chargeSlopeAlgebra hs hr]
  exact sum_kernel_lower S p q b u t (signedUnit t/(s*r s u))
    hu hp hq hsupp hpm hqm hbp hbq

theorem interpolate_second_moment {ι Bins : Type*}
    (I : Finset ι) (S : Finset Bins) (α : ι → ℝ)
    (p q : ι → Bins → ℝ) (b : Bins → ℝ) (u v : ℝ)
    (hp : (∑ i ∈ I, α i * ∑ j ∈ S, p i j*(b j)^2) = v)
    (hq : (∑ i ∈ I, α i * ∑ j ∈ S, q i j*(b j)^2) = v) :
    (∑ i ∈ I, α i * ∑ j ∈ S, weight (p i j) (q i j) u*(b j)^2) = v := by
  have hj (i : ι) (j : Bins) : weight (p i j) (q i j) u*(b j)^2 =
      q i j*(b j)^2 + u*(p i j*(b j)^2-q i j*(b j)^2) := by unfold weight; ring
  have hi (i : ι) :
      α i*(∑ j ∈ S, weight (p i j) (q i j) u*(b j)^2) =
      α i*(∑ j ∈ S, q i j*(b j)^2) +
        u*(α i*(∑ j ∈ S, p i j*(b j)^2)-α i*(∑ j ∈ S, q i j*(b j)^2)) := by
    simp_rw [hj, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  simp_rw [hi, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hp, hq]
  ring

#print axioms signedUnit_mul
#print axioms signedUnit_sq
#print axioms chargeSlopeAlgebra
#print axioms sum_kernel_charge
#print axioms interpolate_second_moment

end FirstChargeProof
end ForgettingQuantum

