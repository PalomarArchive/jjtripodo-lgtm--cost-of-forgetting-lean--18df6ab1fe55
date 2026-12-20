module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.ByContra

@[expose] public section

open Set
open scoped BigOperators

namespace ForgettingQuantum
namespace FiniteKLGibbsProof

theorem finite_log_jensen {I : Type*} (T : Finset I) (w x : I → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ w i) (hm : (∑ i ∈ T, w i) = 1)
    (hx : ∀ i ∈ T, 0 < x i) :
    (∑ i ∈ T, w i*Real.log (x i)) ≤ Real.log (∑ i ∈ T, w i*x i) := by
  simpa only [smul_eq_mul] using
    ConcaveOn.le_map_sum (StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi) hw hm hx

theorem finite_KL_from_positive_tests {I : Type*} (T : Finset I) (p q : I → ℝ) (D : ℝ)
    (hp : ∀ i ∈ T, 0 ≤ p i) (hq : ∀ i ∈ T, 0 ≤ q i)
    (hsupp : ∀ i ∈ T, q i=0 → p i=0)
    (hmP : (∑ i ∈ T, p i)=1) (hmQ : (∑ i ∈ T, q i)=1)
    (h : ∀ a : I → ℝ, (∀ i ∈ T, 0 < a i) →
      (∑ i ∈ T, p i*Real.log (a i)) - Real.log (∑ i ∈ T, q i*a i) ≤ D) :
    (∑ i ∈ T, p i*(Real.log (p i)-Real.log (q i))) ≤ D := by
  let K := ∑ i ∈ T, p i*(Real.log (p i)-Real.log (q i))
  by_contra! hgap
  let ε := (K-D)/2
  have hε : 0 < ε := by
    unfold ε K
    linarith only [hgap]
  let a := fun i => if q i = 0 then 1 else (p i+ε*q i)/q i
  have ha (i : I) (hi : i ∈ T) : 0 < a i := by
    by_cases h0 : q i=0
    · simp [a,h0]
    · have hq' : 0 < q i := lt_of_le_of_ne (hq i hi) (fun hz => h0 hz.symm)
      rw [show a i=(p i+ε*q i)/q i by simp [a,h0]]
      exact div_pos (add_pos_of_nonneg_of_pos (hp i hi) (mul_pos hε hq')) hq'
  have hqa (i : I) (hi : i ∈ T) : q i*a i=p i+ε*q i := by
    by_cases h0 : q i=0
    · simp [a,h0,hsupp i hi h0]
    · simp only [a,h0,ite_false]
      rw [mul_comm (q i), div_mul_cancel₀ _ h0]
  have hsum : (∑ i ∈ T, q i*a i)=1+ε := by
    calc
      _ = ∑ i ∈ T, (p i+ε*q i) := Finset.sum_congr rfl hqa
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,hmP,hmQ,mul_one]
  have hpLog : K ≤ ∑ i ∈ T, p i*Real.log (a i) := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases hp0 : p i=0
    · simp [hp0]
    · have hp' : 0 < p i := lt_of_le_of_ne (hp i hi) (fun hz => hp0 hz.symm)
      have hq0 : q i ≠ 0 := fun h0 => hp0 (hsupp i hi h0)
      have hq' : 0 < q i := lt_of_le_of_ne (hq i hi) hq0.symm
      have hle : p i/q i ≤ a i := by
        simp only [a,hq0,ite_false]
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hε.le hq'.le)) hq'.le
      have hlog := Real.log_le_log (div_pos hp' hq') hle
      rw [Real.log_div hp0 hq0] at hlog
      exact mul_le_mul_of_nonneg_left hlog hp'.le
  have hv := h a ha
  rw [hsum] at hv
  have hln := Real.log_le_sub_one_of_pos (show 0 < 1+ε by linarith only [hε])
  have hbad : K ≤ D+ε := by linarith only [hpLog,hv,hln]
  unfold ε at hbad
  unfold K at hbad
  linarith only [hbad,hgap]

#print axioms finite_log_jensen
#print axioms finite_KL_from_positive_tests

end FiniteKLGibbsProof
end ForgettingQuantum
