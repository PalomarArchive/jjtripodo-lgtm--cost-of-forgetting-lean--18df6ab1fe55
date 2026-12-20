module

public import ForgettingQuantumOppositeEndpointProof
public import Mathlib.Analysis.Convex.Deriv
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.NormNum

@[expose] public section

open Set Filter

namespace ForgettingQuantum
namespace OppositeSqrtConvexProof
open OppositeCurvatureProof OppositeEndpointProof

noncomputable def g (D x : ℝ) := Real.sqrt (binaryShape x+D)
noncomputable def gSlope (D x : ℝ) := slopeLog x/(2*g D x)
noncomputable def gCurvature (D x : ℝ) :=
  (2*(binaryShape x+D)/(1-x^2)-(slopeLog x)^2)/(4*(g D x)^3)

theorem gSlope_deriv {x D : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hD : 0 ≤ D) :
    HasDerivAt (gSlope D) (gCurvature D x) x := by
  have hx' : x ∈ Ico (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  have hg : 0 < g D x := Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (binaryShape_pos hx) hD)
  have hden : 2*g D x ≠ 0 := mul_ne_zero two_ne_zero hg.ne'
  have hd := (slopeLog_deriv hx').div ((sqrtShape_deriv hx hD).const_mul (2:ℝ)) hden
  have hg2 : (g D x)^2 = binaryShape x+D :=
    Real.sq_sqrt (add_nonneg (binaryShape_pos hx).le hD)
  convert hd using 1
  · rfl
  · change (2*(binaryShape x+D)/(1-x^2)-(slopeLog x)^2)/(4*(g D x)^3) =
    ((1/(1-x^2))*(2*g D x)-slopeLog x*(2*(slopeLog x/(2*g D x))))/(2*g D x)^2
    rw [← hg2]
    field_simp [hg.ne', (denominators hx').2.2.ne']; ring

theorem gCurvature_nonnegative {x D : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hD : 0 ≤ D) :
    0 ≤ gCurvature D x := by
  have hx' : x ∈ Ico (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  unfold gCurvature
  rw [binaryShape_eq_signedEntropy hx']
  exact div_nonneg (curvature_numerator_nonnegative hx' hD)
    (mul_nonneg (by norm_num) (pow_nonneg (Real.sqrt_nonneg _) _))

theorem deriv_g_eq_gSlope {x D : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hD : 0 ≤ D) :
    deriv (g D) x = gSlope D x :=
  (sqrtShape_deriv hx hD).deriv

theorem gConvex {D : ℝ} (hD : 0 ≤ D) : ConvexOn ℝ (Icc (0:ℝ) 1) (g D) := by
  have h1 (x : ℝ) (hx : x ∈ interior (Icc (0:ℝ) 1)) :
      HasDerivAt (g D) (gSlope D x) x := by
    rw [interior_Icc] at hx
    exact sqrtShape_deriv hx hD
  have h2 (x : ℝ) (hx : x ∈ interior (Icc (0:ℝ) 1)) :
      HasDerivAt (deriv (g D)) (gCurvature D x) x := by
    rw [interior_Icc] at hx
    apply (gSlope_deriv hx hD).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact deriv_g_eq_gSlope hy hD
  refine convexOn_of_deriv2_nonneg (convex_Icc (0:ℝ) 1)
    (sqrtShape_continuous D).continuousOn
    (fun x hx => (h1 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h2 x hx).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  change 0 ≤ deriv (deriv (g D)) x
  rw [(h2 x hx).deriv]
  rw [interior_Icc] at hx
  exact gCurvature_nonnegative hx hD

#print axioms gSlope_deriv
#print axioms gCurvature_nonnegative
#print axioms deriv_g_eq_gSlope
#print axioms gConvex

end OppositeSqrtConvexProof
end ForgettingQuantum

