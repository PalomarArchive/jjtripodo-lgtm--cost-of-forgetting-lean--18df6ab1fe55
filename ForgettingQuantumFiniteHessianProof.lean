module

public import ForgettingQuantumKLPrimitiveProof
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.FieldSimp

@[expose] public section

open Set
open scoped BigOperators

namespace ForgettingQuantum
namespace FiniteHessianProof
open KLPrimitiveProof

theorem centered_difference_mean {ι : Type*} (S : Finset ι)
    (p q b : ι → ℝ) (t c : ℝ)
    (hp : (∑ i ∈ S, p i) = 1) (hq : (∑ i ∈ S, q i) = 1)
    (hbp : (∑ i ∈ S, p i*b i) = t) (hbq : (∑ i ∈ S, q i*b i) = 0) :
    (∑ i ∈ S, (p i-q i)*(b i-c)) = t := by
  have hi (i : ι) : (p i-q i)*(b i-c) =
      (p i*b i-q i*b i) - c*(p i-q i) := by ring
  simp_rw [hi, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_sub_distrib,hp,hq,hbp,hbq]
  ring

theorem centered_second_moment {ι : Type*} (S : Finset ι)
    (μ b : ι → ℝ) (c : ℝ)
    (hm : (∑ i ∈ S, μ i) = 1) (hc : (∑ i ∈ S, μ i*b i) = c) :
    (∑ i ∈ S, μ i*(b i-c)^2) = (∑ i ∈ S, μ i*(b i)^2) - c^2 := by
  have hi (i : ι) : μ i*(b i-c)^2 =
      (μ i*(b i)^2-(2*c)*(μ i*b i)) + c^2*μ i := by ring
  simp_rw [hi, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hm,hc]
  ring

theorem interpolated_mass {ι : Type*} (S : Finset ι) (p q : ι → ℝ) (u : ℝ)
    (hp : (∑ i ∈ S, p i) = 1) (hq : (∑ i ∈ S, q i) = 1) :
    (∑ i ∈ S, weight (p i) (q i) u) = 1 := by
  simp only [weight, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hp, hq]
  ring

theorem interpolated_mean {ι : Type*} (S : Finset ι) (p q b : ι → ℝ) (u t : ℝ)
    (hp : (∑ i ∈ S, p i*b i) = t) (hq : (∑ i ∈ S, q i*b i) = 0) :
    (∑ i ∈ S, weight (p i) (q i) u*b i) = u*t := by
  have hi (i : ι) : weight (p i) (q i) u*b i =
      q i*b i + u*(p i*b i-q i*b i) := by unfold weight; ring
  simp_rw [hi, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hp, hq]
  ring

theorem scalar_square_lower (μ d z l : ℝ) (hμ : 0 ≤ μ) (hzero : μ = 0 → d = 0) :
    (2*l)*(d*z) - l^2*(μ*z^2) ≤ d^2/μ := by
  rcases eq_or_lt_of_le hμ with h0 | hpos
  · rw [← h0, hzero h0.symm]
    simp
  · have he : d^2/μ - ((2*l)*(d*z) - l^2*(μ*z^2)) =
        (d-l*μ*z)^2/μ := by
      field_simp [hpos.ne'] ; ring
    apply sub_nonneg.mp
    rw [he]
    exact div_nonneg (sq_nonneg _) hμ

theorem sum_kernel_lower {ι : Type*} (S : Finset ι) (p q b : ι → ℝ) (u t l : ℝ)
    (hu : u ∈ Ioo (0:ℝ) 1) (hp : ∀ i ∈ S, 0 ≤ p i) (hq : ∀ i ∈ S, 0 ≤ q i)
    (hsupp : ∀ i ∈ S, q i = 0 → p i = 0)
    (hpm : (∑ i ∈ S, p i) = 1) (hqm : (∑ i ∈ S, q i) = 1)
    (hbp : (∑ i ∈ S, p i*b i) = t) (hbq : (∑ i ∈ S, q i*b i) = 0) :
    (1-u)*(2*l*t - l^2*((∑ i ∈ S, weight (p i) (q i) u*(b i)^2) - (u*t)^2)) ≤
      ∑ i ∈ S, kernel (p i) (q i) u := by
  have hi (i : ι) (his : i ∈ S) :
      (2*l)*((p i-q i)*(b i-u*t)) - l^2*(weight (p i) (q i) u*(b i-u*t)^2) ≤
        (p i-q i)^2/weight (p i) (q i) u := by
    apply scalar_square_lower
    · rcases eq_or_lt_of_le (hq i his) with h0 | hpos
      · simp [weight, ← h0, hsupp i his h0.symm]
      · exact (weight_pos (hp i his) hpos hu.1.le hu.2).le
    · intro hw
      rcases eq_or_lt_of_le (hq i his) with h0 | hpos
      · rw [← h0, hsupp i his h0.symm, sub_self]
      · exact ((weight_pos (hp i his) hpos hu.1.le hu.2).ne' hw).elim
  have hsum := Finset.sum_le_sum (s := S) hi
  have hd := centered_difference_mean S p q b t (u*t) hpm hqm hbp hbq
  have hv := centered_second_moment S (fun i => weight (p i) (q i) u) b (u*t)
    (interpolated_mass S p q u hpm hqm) (interpolated_mean S p q b u t hbp hbq)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hd, hv] at hsum
  have hscaled := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hu.2.le)
  simpa only [kernel, mul_assoc, ← Finset.mul_sum, mul_div_assoc] using hscaled

#print axioms centered_difference_mean
#print axioms centered_second_moment
#print axioms interpolated_mass
#print axioms interpolated_mean
#print axioms scalar_square_lower
#print axioms sum_kernel_lower

end FiniteHessianProof
end ForgettingQuantum

