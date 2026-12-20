module

public import ForgettingQuantumFirstChargeProof
meta import Mathlib.Tactic.Ring

@[expose] public section

open Set
open scoped BigOperators

namespace ForgettingQuantum
namespace FirstChargeAssemblyProof
open KLPrimitiveProof ScalarComparisonProof ScalarPrimitivesProof FiniteHessianProof FirstChargeProof

theorem calibrated_first_charge {Rows Bins : Type*}
    (I : Finset Rows) (S : Finset Bins) (α : Rows → ℝ)
    (p q : Rows → Bins → ℝ) (b : Bins → ℝ) (t : Rows → ℝ) (s v : ℝ)
    (hs : 0 < s) (hs' : s < 1) (hw : ∀ i ∈ I, 0 ≤ α i)
    (hp : ∀ i ∈ I, ∀ j ∈ S, 0 ≤ p i j)
    (hq : ∀ i ∈ I, ∀ j ∈ S, 0 ≤ q i j)
    (hsupp : ∀ i ∈ I, ∀ j ∈ S, q i j = 0 → p i j = 0)
    (hpm : ∀ i ∈ I, (∑ j ∈ S, p i j) = 1)
    (hqm : ∀ i ∈ I, (∑ j ∈ S, q i j) = 1)
    (hbp : ∀ i ∈ I, (∑ j ∈ S, p i j*b j) = t i)
    (hbq : ∀ i ∈ I, (∑ j ∈ S, q i j*b j) = 0)
    (hvp : (∑ i ∈ I, α i * ∑ j ∈ S, p i j*(b j)^2) = v)
    (hvq : (∑ i ∈ I, α i * ∑ j ∈ S, q i j*(b j)^2) = v) :
    (∑ i ∈ I, α i*(2*|t i|/s))*(J s/s^2) -
        (v/s^2)*(h s 1/(2*s)) +
        (∑ i ∈ I, α i*((t i)^2/s^2))*(L s/s^4) ≤
      ∑ i ∈ I, α i*(∑ j ∈ S, p i j*(Real.log (p i j)-Real.log (q i j))) := by
  let G := fun u => ∑ i ∈ I, α i*(∑ j ∈ S, primitive (p i j) (q i j) u)
  let dG := fun u => ∑ i ∈ I, α i*(∑ j ∈ S, kernel (p i j) (q i j) u)
  have hc : ContinuousOn G (Icc (0:ℝ) 1) := by
    have all (i : Rows) (hi : i ∈ I) : ContinuousOn
        (fun u => α i*(∑ j ∈ S, primitive (p i j) (q i j) u)) (Icc (0:ℝ) 1) :=
      continuous_const.continuousOn.mul
        (sum_primitive_continuous S (p i) (q i) (hp i hi) (hq i hi) (hsupp i hi))
    have aggregate (T : Finset Rows)
        (hT : ∀ i ∈ T, ContinuousOn
          (fun u => α i*(∑ j ∈ S, primitive (p i j) (q i j) u)) (Icc (0:ℝ) 1)) :
        ContinuousOn (fun u => ∑ i ∈ T, α i*(∑ j ∈ S, primitive (p i j) (q i j) u))
          (Icc (0:ℝ) 1) := by
      classical
      induction T using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Icc 0 1))
      | @insert i T hit ih =>
        simp only [Finset.sum_insert hit]
        exact (hT i (Finset.mem_insert_self i T)).add
          (ih (fun j hj => hT j (Finset.mem_insert_of_mem hj)))
    exact aggregate I all
  have hd (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : HasDerivAt G (dG u) u := by
    apply HasDerivAt.fun_sum
    intro i hi
    exact (sum_primitive_deriv S (p i) (q i) (hp i hi) (hq i hi) (hsupp i hi) hu).const_mul _
  have hstep (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
      (∑ i ∈ I, α i*(2*|t i|/s))*((1-u)/r s u) -
        (v/s^2)*((1-u)/(r s u)^2) +
        (∑ i ∈ I, α i*((t i)^2/s^2))*((1-u)*u^2/(r s u)^2) ≤ dG u := by
    let M := fun i => ∑ j ∈ S, weight (p i j) (q i j) u*(b j)^2
    let A' := (1-u)/r s u
    let B' := (1-u)/(r s u)^2
    let H' := (1-u)*u^2/(r s u)^2
    have hi (i : Rows) (hi : i ∈ I) :
        α i*((2*|t i|/s)*A' - (M i/s^2)*B' + ((t i)^2/s^2)*H') ≤
          α i*(∑ j ∈ S, kernel (p i j) (q i j) u) :=
      mul_le_mul_of_nonneg_left
        (sum_kernel_charge S (p i) (q i) b s u (t i) hs hs' hu
          (hp i hi) (hq i hi) (hsupp i hi) (hpm i hi) (hqm i hi) (hbp i hi) (hbq i hi))
        (hw i hi)
    have hv : (∑ i ∈ I, α i*M i) = v :=
      interpolate_second_moment I S α p q b u v hvp hvq
    have ha (i : Rows) :
        α i*((2*|t i|/s)*A' - (M i/s^2)*B' + ((t i)^2/s^2)*H') =
        (α i*(2*|t i|/s))*A' - (α i*M i/s^2)*B' +
            (α i*((t i)^2/s^2))*H' := by ring
    have hh := Finset.sum_le_sum hi
    have hm : (∑ i ∈ I, α i*M i/s^2) = v/s^2 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, hv]
    simp_rw [ha, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at hh
    rw [hm] at hh
    exact hh
  have hbound := takeScalarCharge hs hs' (∑ i ∈ I, α i*(2*|t i|/s))
    (v/s^2) (∑ i ∈ I, α i*((t i)^2/s^2)) G dG hc hd hstep
  have he : G 1-G 0 = ∑ i ∈ I, α i*(∑ j ∈ S, p i j*(Real.log (p i j)-Real.log (q i j))) := by
    unfold G
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_sub, sum_primitive_endpoint_diff S (p i) (q i) ((hpm i hi).trans (hqm i hi).symm)]
  rw [he] at hbound
  exact hbound

#print axioms calibrated_first_charge

end FirstChargeAssemblyProof
end ForgettingQuantum

