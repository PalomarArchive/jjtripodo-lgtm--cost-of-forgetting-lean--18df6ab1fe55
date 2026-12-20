module

public import ForgettingClassicalEndpointJensen
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

namespace ForgettingClassicalEndpointEnvelope
open Finset Set
open scoped BigOperators
noncomputable section
variable {E : Type*} [Fintype E]

/-- A conditional squared-bias variance is bounded by one whenever
the posterior sign mean is in [-1,1]. Useful before envelope Jensen. -/
theorem conditional_variance_unit (p x : E → ℝ)
    (hp : ∀ i,0≤p i) (hprob : ∑ i,p i=1) (hx : ∀ i, x i ∈ Icc (-1:ℝ) 1) :
    (∑ i,p i*(x i)^2)-(∑ i,p i*x i)^2 ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact sub_nonneg.mpr (ForgettingClassicalFinitePath.weighted_square_jensen p x hp hprob)
  · have hsq : ∀ i, (x i)^2≤1 := by
      intro i
      nlinarith [(hx i).1,(hx i).2,
        mul_nonneg (sub_nonneg.mpr (hx i).2) (by linarith [(hx i).1] : 0≤1+x i)]
    have hU : (∑ i,p i*(x i)^2) ≤ 1 := calc
      _ ≤ ∑ i,p i*1 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hsq i) (hp i)
      _ = 1 := by simpa using hprob
    linarith [sq_nonneg (∑ i,p i*x i)]

/-- Distinct from conditional quadratic Jensen. This applies convexity to
the manuscript envelope C only after aggregating the exact context variances. -/
theorem envelope_of_contexts (cost : ℝ → ℝ)
    (conv : ConvexOn ℝ (Icc (0:ℝ) 1) cost)
    (mono : MonotoneOn cost (Icc (0:ℝ) 1))
    (p W : E → ℝ) (hp : ∀ i,0≤p i) (hprob : ∑ i,p i=1)
    (hW : ∀ i,W i∈Icc (0:ℝ) 1)
    (v : ℝ) (hv : v∈Icc (0:ℝ) 1) (hret : v≤∑ i,p i*W i) :
    cost v ≤ ∑ i,p i*cost (W i) := by
  have hj : cost (∑ i,p i*W i) ≤ ∑ i,p i*cost (W i) := by
    simpa only [smul_eq_mul] using conv.map_sum_le
      (fun i _ => hp i) hprob (fun i _ => hW i)
  have hw : (∑ i,p i*W i) ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hW i).1
    · calc
        _ ≤ ∑ i,p i*1 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hW i).2 (hp i)
        _ = 1 := by simpa using hprob
  exact (mono hv hw hret).trans hj

/-- The paid-cut input is obtained by integrating the local certified
two-hop inequality and using retention comparison; no extra affine
convexification or extra constant is introduced by the adapter. -/
theorem paid_cut_of_contexts
    (cost : ℝ → ℝ) (conv : ConvexOn ℝ (Icc (0:ℝ) 1) cost)
    (mono : MonotoneOn cost (Icc (0:ℝ) 1))
    (p W L R : E → ℝ) (hp : ∀ i,0≤p i) (hprob : ∑ i,p i=1)
    (hW : ∀ i,W i∈Icc (0:ℝ) 1)
    (v : ℝ) (hv : v∈Icc (0:ℝ) 1) (hret : v≤∑ i,p i*W i)
    (hlocal : ∀ i,0<p i → 2*cost (W i)≤L i+R i) :
    2*cost v≤(∑ i,p i*L i)+(∑ i,p i*R i) := by
  have hj := envelope_of_contexts cost conv mono p W hp hprob hW v hv hret
  have hpay : (∑ i, p i*(2*cost (W i))) ≤ ∑ i,p i*(L i+R i) := by
    apply Finset.sum_le_sum
    intro i _
    rcases eq_or_lt_of_le (hp i) with h0 | hpos
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (hlocal i hpos) (hp i)
  calc
    _ ≤ 2*(∑ i,p i*cost (W i)) := mul_le_mul_of_nonneg_left hj (by norm_num)
    _ = ∑ i,p i*(2*cost (W i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i,p i*(L i+R i) := hpay
    _ = _ := by simp only [mul_add,Finset.sum_add_distrib]

#print axioms ForgettingClassicalEndpointEnvelope.conditional_variance_unit
#print axioms ForgettingClassicalEndpointEnvelope.envelope_of_contexts
#print axioms ForgettingClassicalEndpointEnvelope.paid_cut_of_contexts
end
end ForgettingClassicalEndpointEnvelope
