module

public import ForgettingQuantumScalarComparisonProof
public import ForgettingQuantumKLPrimitive
public import Mathlib.Analysis.Calculus.Deriv.Add
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Ring

@[expose] public section

open Set
open scoped BigOperators

namespace ForgettingQuantum
namespace KLPrimitiveProof

noncomputable def weight (p q u : ℝ) := q+u*(p-q)
noncomputable def primitive (p q u : ℝ) := p*Real.log (weight p q u)+(1-u)*(p-q)
noncomputable def kernel (p q u : ℝ) := (1-u)*(p-q)^2/weight p q u

theorem weight_pos {p q u : ℝ} (hp : 0 ≤ p) (hq : 0 < q)
    (hu₀ : 0 ≤ u) (hu₁ : u < 1) : 0 < weight p q u := by
  have ha := mul_pos (sub_pos.mpr hu₁) hq
  have hb := mul_nonneg hu₀ hp
  unfold weight
  nlinarith only [ha,hb]

theorem primitive_continuousOn {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hsupp : q = 0 → p = 0) : ContinuousOn (primitive p q) (Icc (0:ℝ) 1) := by
  rcases eq_or_lt_of_le hp with hp0 | hp'
  · rw [← hp0]
    have he : primitive 0 q = fun u : ℝ => (1-u)*(-q) := by
      funext u
      simp [primitive]
    rw [he]
    exact (((continuous_const : Continuous (fun _ : ℝ => (1:ℝ))).sub
      continuous_id).mul continuous_const).continuousOn
  · have hq' : 0 < q := lt_of_le_of_ne hq (fun h0 => hp'.ne' (hsupp h0.symm))
    have hpos (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : weight p q u ≠ 0 := by
      rcases lt_or_eq_of_le hu.2 with hlt | he
      · exact (weight_pos hp hq' hu.1 hlt).ne'
      · rw [he]
        have h1 : weight p q 1 = p := by unfold weight; ring
        rw [h1]
        exact hp'.ne'
    have hc : Continuous (weight p q) :=
      continuous_const.add (continuous_id.mul continuous_const)
    unfold primitive
    exact (continuous_const.continuousOn.mul (hc.continuousOn.log hpos)).add
      (((continuous_const : Continuous (fun _ : ℝ => (1:ℝ))).sub
        continuous_id).mul continuous_const).continuousOn

theorem primitive_deriv {p q u : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hsupp : q = 0 → p = 0) (hu : u ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (primitive p q) (kernel p q u) u := by
  rcases eq_or_lt_of_le hq with h0 | hq'
  · have hp0 := hsupp h0.symm
    rw [← h0, hp0]
    have he : primitive 0 0 = fun _ : ℝ => 0 := by
      funext x
      simp [primitive]
    rw [he]
    simpa [kernel,weight] using (hasDerivAt_const u (0:ℝ))
  · have hfun : primitive p q = klPrimitive p q := by
      funext x
      simp only [primitive, weight, klPrimitive]
    rw [hfun]
    simpa only [kernel, weight] using
      klPrimitive_deriv p q u (weight_pos hp hq' hu.1.le hu.2)

theorem endpoint_diff (p q : ℝ) :
    primitive p q 1 - primitive p q 0 =
      p*(Real.log p - Real.log q) - (p-q) := by
  simpa only [primitive, weight, klPrimitive] using klPrimitive_endpoint_sub p q

theorem sum_primitive_continuous {ι : Type*} (t : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ t, 0 ≤ p i) (hq : ∀ i ∈ t, 0 ≤ q i)
    (hsupp : ∀ i ∈ t, q i = 0 → p i = 0) :
    ContinuousOn (fun u => ∑ i ∈ t, primitive (p i) (q i) u) (Icc (0:ℝ) 1) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Icc 0 1))
  | @insert i t hit ih =>
    simp only [Finset.sum_insert hit]
    exact (primitive_continuousOn (hp i (Finset.mem_insert_self i t))
      (hq i (Finset.mem_insert_self i t)) (hsupp i (Finset.mem_insert_self i t))).add
      (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj))
        (fun j hj => hq j (Finset.mem_insert_of_mem hj))
        (fun j hj => hsupp j (Finset.mem_insert_of_mem hj)))

theorem sum_primitive_deriv {ι : Type*} (t : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ t, 0 ≤ p i) (hq : ∀ i ∈ t, 0 ≤ q i)
    (hsupp : ∀ i ∈ t, q i = 0 → p i = 0) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => ∑ i ∈ t, primitive (p i) (q i) x)
      (∑ i ∈ t, kernel (p i) (q i) u) u :=
  HasDerivAt.fun_sum fun i hi => primitive_deriv (hp i hi) (hq i hi) (hsupp i hi) hu

theorem sum_primitive_endpoint_diff {ι : Type*} (t : Finset ι) (p q : ι → ℝ)
    (hmass : (∑ i ∈ t, p i) = ∑ i ∈ t, q i) :
    (∑ i ∈ t, primitive (p i) (q i) 1) - (∑ i ∈ t, primitive (p i) (q i) 0) =
      ∑ i ∈ t, p i*(Real.log (p i)-Real.log (q i)) := by
  rw [← Finset.sum_sub_distrib]
  simp only [endpoint_diff]
  have hd : (∑ i ∈ t, (p i-q i)) = 0 := by rw [Finset.sum_sub_distrib, hmass, sub_self]
  rw [Finset.sum_sub_distrib, hd, sub_zero]

#print axioms weight_pos
#print axioms primitive_continuousOn
#print axioms primitive_deriv
#print axioms endpoint_diff
#print axioms sum_primitive_continuous
#print axioms sum_primitive_deriv
#print axioms sum_primitive_endpoint_diff

end KLPrimitiveProof
end ForgettingQuantum

