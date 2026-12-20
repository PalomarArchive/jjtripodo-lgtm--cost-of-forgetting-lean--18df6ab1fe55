module

public import ForgettingQuantumScalarPrimitivesProof
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.NormNum

@[expose] public section

open Set

namespace ForgettingQuantum
namespace OppositeCurvatureProof

noncomputable def slopeLog (x : ℝ) : ℝ := (Real.log (1+x)-Real.log (1-x))/2
noncomputable def signedEntropy (x : ℝ) : ℝ := x*slopeLog x+Real.log (1-x^2)/2
noncomputable def curvatureInvariant (x : ℝ) : ℝ := 2*signedEntropy x-(1-x^2)*(slopeLog x)^2

theorem denominators {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    0 < 1+x ∧ 0 < 1-x ∧ 0 < 1-x^2 := by
  have ha : 0 < 1+x := by linarith only [hx.1]
  have hb : 0 < 1-x := sub_pos.mpr hx.2
  refine ⟨ha,hb,?_⟩
  have he : 1-x^2 = (1+x)*(1-x) := by ring
  rw [he]
  exact mul_pos ha hb

theorem slopeLog_deriv {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt slopeLog (1/(1-x^2)) x := by
  have hz := denominators hx
  have hd1 : HasDerivAt (fun z : ℝ => 1+z) 1 x := by
    convert (hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x) using 1
    · rfl
    · ring
  have hd2 : HasDerivAt (fun z : ℝ => 1-z) (-1) x := by
    convert (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x) using 1
    · rfl
    · ring
  have hl1 := (Real.hasDerivAt_log hz.1.ne').comp x hd1
  have hl2 := (Real.hasDerivAt_log hz.2.1.ne').comp x hd2
  convert ((hl1.sub hl2).div_const (2:ℝ)) using 1
  · rfl
  · field_simp [hz.1.ne', hz.2.1.ne', hz.2.2.ne']; ring

theorem negSquare_deriv (x : ℝ) :
    HasDerivAt (fun z : ℝ => 1-z^2) (-2*x) x := by
  have hf : ScalarPrimitivesProof.r 1 = fun z : ℝ => 1-z^2 := by
    funext z
    simp [ScalarPrimitivesProof.r]
  simpa only [hf, one_pow, mul_one] using (ScalarPrimitivesProof.rDeriv 1 x)

theorem signedEntropy_deriv {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt signedEntropy (slopeLog x) x := by
  have hz := denominators hx
  have hl := (Real.hasDerivAt_log hz.2.2.ne').comp x (negSquare_deriv x)
  have hd := ((hasDerivAt_id x).mul (slopeLog_deriv hx)).add (hl.div_const (2:ℝ))
  convert hd using 1
  · rfl
  · change slopeLog x = 1*slopeLog x+x*(1/(1-x^2))+(1-x^2)⁻¹*(-2*x)/2
    field_simp [hz.2.2.ne']; ring

theorem curvatureInvariant_deriv {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt curvatureInvariant (2*x*(slopeLog x)^2) x := by
  have hz := denominators hx
  have hd := ((signedEntropy_deriv hx).const_mul (2:ℝ)).sub
    ((negSquare_deriv x).mul ((slopeLog_deriv hx).pow 2))
  convert hd using 1
  · rfl
  · change 2*x*(slopeLog x)^2 = 2*slopeLog x-((-2*x)*(slopeLog x)^2+(1-x^2)*(2*slopeLog x^(2-1)*(1/(1-x^2))))
    field_simp [hz.2.2.ne']; ring

theorem curvatureInvariant_nonneg {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    0 ≤ curvatureInvariant x := by
  have hc : ContinuousOn curvatureInvariant (Icc (0:ℝ) x) := by
    intro t ht
    exact (curvatureInvariant_deriv ⟨ht.1,ht.2.trans_lt hx.2⟩).continuousAt.continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ interior (Icc (0:ℝ) x)) :
      HasDerivAt curvatureInvariant (2*t*(slopeLog t)^2) t := by
    rw [interior_Icc] at ht
    exact curvatureInvariant_deriv ⟨ht.1.le,ht.2.trans hx.2⟩
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) x) hc
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hd t ht).deriv]
      rw [interior_Icc] at ht
      exact mul_nonneg (mul_nonneg (by norm_num) ht.1.le) (sq_nonneg _))
  have h0 : curvatureInvariant 0 = 0 := by simp [curvatureInvariant,signedEntropy,slopeLog]
  simpa only [h0] using hm ⟨le_rfl,hx.1⟩ ⟨hx.1,le_rfl⟩ hx.1

theorem curvature_numerator_nonnegative {x D : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hD : 0 ≤ D) :
    0 ≤ 2*(signedEntropy x + D)/(1-x^2) - (slopeLog x)^2 := by
  have hd := denominators hx
  have hinv := curvatureInvariant_nonneg hx
  unfold curvatureInvariant at hinv
  have hh : 0 ≤ 2*(signedEntropy x+D)-(1-x^2)*(slopeLog x)^2 := by
    linarith only [hinv,hD]
  have he : 2*(signedEntropy x+D)/(1-x^2)-(slopeLog x)^2 =
      (2*(signedEntropy x+D)-(1-x^2)*(slopeLog x)^2)/(1-x^2) := by
    field_simp [hd.2.2.ne']
  rw [he]
  exact div_nonneg hh hd.2.2.le

#print axioms denominators
#print axioms slopeLog_deriv
#print axioms negSquare_deriv
#print axioms signedEntropy_deriv
#print axioms curvatureInvariant_deriv
#print axioms curvatureInvariant_nonneg
#print axioms curvature_numerator_nonnegative

end OppositeCurvatureProof
end ForgettingQuantum

