module

public import ForgettingQuantumOppositeSqrtConvexProof
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.FieldSimp

@[expose] public section

open Set

namespace ForgettingQuantum
namespace OppositeTangentProof
open OppositeCurvatureProof OppositeEndpointProof OppositeSqrtConvexProof

theorem gSupportingLine {s x D : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) (hD : 0 ≤ D) :
    g D s + gSlope D s*(x-s) ≤ g D x := by
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le⟩
  have hd : HasDerivAt (g D) (gSlope D s) s := sqrtShape_deriv hs hD
  rcases lt_trichotomy x s with hx' | hx' | hx'
  · have hle := (gConvex hD).slope_le_of_hasDerivAt hx hs' hx' hd
    rw [slope_def_field] at hle
    have hh := (div_le_iff₀ (sub_pos.mpr hx')).mp hle
    nlinarith only [hh]
  · simp [hx']
  · have hle := (gConvex hD).le_slope_of_hasDerivAt hs' hx hx' hd
    rw [slope_def_field] at hle
    have hh := (le_div_iff₀ (sub_pos.mpr hx')).mp hle
    linarith only [hh]

theorem paperTangent {s x D : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) (hD : 0 ≤ D)
    (hDval : D = slopeLog s*s/2-2*binaryShape s) :
    slopeLog s*x ≤ 2*binaryShape s+2*g D s*g D x := by
  have hg : 0 < g D s :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (binaryShape_pos hs) hD)
  have hg2 : (g D s)^2 = binaryShape s+D :=
    Real.sq_sqrt (add_nonneg (binaryShape_pos hs).le hD)
  have h := mul_le_mul_of_nonneg_left (gSupportingLine hs hx hD)
    (show 0 ≤ 2*g D s from mul_nonneg zero_le_two hg.le)
  have hc : (2*g D s)*gSlope D s = slopeLog s := by
    unfold gSlope
    field_simp [hg.ne']
  rw [mul_add, ← mul_assoc, hc] at h
  nlinarith only [h,hg2,hDval]

#print axioms gSupportingLine
#print axioms paperTangent

end OppositeTangentProof
end ForgettingQuantum

