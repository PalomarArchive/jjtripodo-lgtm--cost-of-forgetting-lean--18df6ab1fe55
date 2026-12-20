module

public import ForgettingQuantumBinaryTentReuseProof
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.NormNum

@[expose] public section

open Set Filter

namespace ForgettingQuantum
namespace OppositeScalarMajorantProof
open OppositeCurvatureProof OppositeEndpointProof OppositeSqrtConvexProof
open OppositeTangentProof OppositePairProof BinaryTentReuseProof

theorem binaryShape_convex : ConvexOn ℝ (Icc (-1:ℝ) 1) binaryShape := by
  have h1 (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
      HasDerivAt binaryShape (slopeLog x) x :=
    ForgettingClassicalBinaryTent.f_hasDerivAt x hx
  have h2 (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
      HasDerivAt (deriv binaryShape) (1/(1-x^2)) x := by
    apply (ForgettingClassicalBinaryTent.g_hasDerivAt x hx).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (h1 y hy).deriv
  refine convexOn_of_deriv2_nonneg (convex_Icc (-1:ℝ) 1)
    binaryShape_continuous.continuousOn ?_ ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (h1 x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (h2 x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    change 0 ≤ deriv (deriv binaryShape) x
    rw [(h2 x hx).deriv]
    have hx₁ : 0 ≤ 1+x := by linarith only [hx.1]
    have hx₂ : 0 ≤ 1-x := by linarith only [hx.2]
    have hprod := mul_nonneg hx₁ hx₂
    exact div_nonneg zero_le_one (by nlinarith only [hprod])

theorem bregman_nonneg {x z : ℝ} (hx : x ∈ Icc (-1:ℝ) 1)
    (hz : z ∈ Ioo (-1:ℝ) 1) : 0 ≤ signBregman x z := by
  have hz' : z ∈ Icc (-1:ℝ) 1 := ⟨hz.1.le,hz.2.le⟩
  have hd : HasDerivAt binaryShape (slopeLog z) z :=
    ForgettingClassicalBinaryTent.f_hasDerivAt z hz
  unfold signBregman
  rcases lt_trichotomy x z with h | h | h
  · have hh := binaryShape_convex.slope_le_of_hasDerivAt hx hz' h hd
    rw [slope_def_field] at hh
    have h' := (div_le_iff₀ (sub_pos.mpr h)).mp hh
    nlinarith only [h']
  · simp [h]
  · have hh := binaryShape_convex.le_slope_of_hasDerivAt hz' hx h hd
    rw [slope_def_field] at hh
    have h' := (le_div_iff₀ (sub_pos.mpr h)).mp hh
    linarith only [h']

theorem binaryShape_nonneg_on_unit {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ binaryShape x := by
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · rw [← h0, binaryShape_endpoints.1]
  rcases lt_or_eq_of_le hx.2 with h1 | h1
  · exact (binaryShape_pos ⟨h0,h1⟩).le
  · rw [h1, binaryShape_endpoints.2]
    exact Real.log_nonneg (by norm_num)

theorem oppositeLinearCharge {s z D : ℝ}
    (hs : s ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ioo (-1:ℝ) 1)
    (hD : 0 ≤ D) (hDval : D = slopeLog s*s/2-2*binaryShape s) :
    ∃ γ : ℝ, ∀ r ∈ Icc (-1:ℝ) 1, ∀ x : ℝ,
      slopeLog s*r*x-signBregman r z ≤
        D+2*binaryShape s*|x|+(binaryShape s+D)*x^2+γ*x := by
  let W := fun r => 2*binaryShape s+2*g D s*Real.sqrt (signBregman r z+D)
  let lower := fun r => slopeLog s*r-W r
  let upper := fun r => slopeLog s*r+W r
  have hgs : 0 ≤ g D s := Real.sqrt_nonneg _
  have hover (r : ℝ) (hr : r ∈ Icc (-1:ℝ) 1)
      (w : ℝ) (hw : w ∈ Icc (-1:ℝ) 1) : lower r ≤ upper w := by
    let a := |r-w|/2
    have ha : a ∈ Icc (0:ℝ) 1 := by
      refine ⟨div_nonneg (abs_nonneg _) (by norm_num),?_⟩
      have hh : |r-w| ≤ 2 := abs_le.mpr ⟨by linarith only [hr.1,hw.2],
        by linarith only [hr.2,hw.1]⟩
      change |r-w|/2 ≤ 1
      linarith only [hh]
    have hp := paperTangent hs ha hD hDval
    have hpair := rootPairFromBinaryTent hr hw hD
      (fun u hu => bregman_nonneg hu hz) (add_nonneg (binaryShape_nonneg_on_unit ha) hD)
    have hpair' := mul_le_mul_of_nonneg_left hpair (mul_nonneg zero_le_two hgs)
    have habs := mul_le_mul_of_nonneg_left (le_abs_self (r-w)) (slopeLog_pos hs).le
    change slopeLog s*r-W r ≤ slopeLog s*w+W w
    unfold W
    dsimp [a,g] at hp hpair' ⊢
    nlinarith only [hp,hpair',habs]
  obtain ⟨γ,hγ⟩ := exists_right_linear_charge
    (show (Icc (-1:ℝ) 1).Nonempty from ⟨0,by norm_num,by norm_num⟩) hover
  refine ⟨γ,fun r hr x => ?_⟩
  have habs : |slopeLog s*r-γ| ≤ W r := by
    obtain ⟨hl,hu⟩ := hγ r hr
    change slopeLog s*r-W r ≤ γ at hl
    change γ ≤ slopeLog s*r+W r at hu
    exact abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
  have hmul : (slopeLog s*r-γ)*x ≤ W r*|x| := by
    calc
      _ ≤ |(slopeLog s*r-γ)*x| := le_abs_self _
      _ = |slopeLog s*r-γ| * |x| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right habs (abs_nonneg x)
  have hp := bregman_nonneg hr hz
  have hsq := sq_nonneg (g D s*|x|-Real.sqrt (signBregman r z+D))
  have hgsq : (g D s)^2 = binaryShape s+D :=
    Real.sq_sqrt (add_nonneg (binaryShape_pos hs).le hD)
  have hrsq : (Real.sqrt (signBregman r z+D))^2 = signBregman r z+D :=
    Real.sq_sqrt (add_nonneg hp hD)
  have hcross : 2*g D s*Real.sqrt (signBregman r z+D)*|x| ≤
      (binaryShape s+D)*x^2+signBregman r z+D := by
    have hxe : (g D s*|x|)^2 = (binaryShape s+D)*x^2 := by
      rw [mul_pow,hgsq,sq_abs]
    nlinarith only [hsq,hrsq,hxe]
  unfold W at hmul
  nlinarith only [hmul,hcross]

#print axioms binaryShape_convex
#print axioms bregman_nonneg
#print axioms binaryShape_nonneg_on_unit
#print axioms oppositeLinearCharge

end OppositeScalarMajorantProof
end ForgettingQuantum

