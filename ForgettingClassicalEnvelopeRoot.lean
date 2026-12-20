module

public import ForgettingClassicalEnvelopeCurvature
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Real.Sqrt

/-! Exact finite-bracket tangent root. The proof avoids a logarithmic
divergence axiom or numerical approximation. Source-only. -/
@[expose] public section

namespace ForgettingClassicalEnvelopeRoot
open Real Set ForgettingClassicalBinaryTent ForgettingClassicalEnvelopeCurvature
noncomputable section

def inflection : ℝ := Real.sqrt (1/2)
def bracketUpper : ℝ := 1-((2:ℝ)^16)⁻¹

theorem inflection_sq : inflection^2=1/2 := Real.sq_sqrt (by norm_num)

theorem inflection_bounds : inflection ∈ Ioo (0:ℝ) bracketUpper := by
  have hc := Real.sqrt_pos.2 (by norm_num : (0:ℝ)<1/2)
  have hb : (0:ℝ)<bracketUpper := by norm_num [bracketUpper]
  refine ⟨hc,?_⟩
  by_contra! H
  have H' := mul_nonneg (sub_nonneg.mpr H) (show 0 ≤ inflection+bracketUpper from add_nonneg hc.le hb.le)
  have Hsq := inflection_sq
  norm_num [bracketUpper] at H'
  nlinarith only [H',Hsq]

theorem bracket_interior : bracketUpper ∈ Ioo (0:ℝ) 1 := by norm_num [bracketUpper]

theorem H_zero : H 0=0 := by simp [H,f_zero]
theorem H₁_zero : H₁ 0=0 := by simp [H₁,g]

theorem f_le_log_two (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : f s≤Real.log 2 := by
  have hP : 0<1+s := by linarith [hs.1]
  have hL : Real.log (1+s)≤Real.log 2 := (Real.log_le_log_iff hP (by norm_num)).mpr (by linarith [hs.2])
  have hlog : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hterm := mul_le_mul_of_nonneg_left hL hP.le
  have hneg := Real.log_nonpos (by linarith [hs.2] : 0≤1-s) (by linarith [hs.1])
  have hterm' := mul_nonpos_of_nonneg_of_nonpos (by linarith [hs.2] : 0≤1-s) hneg
  unfold f
  nlinarith [mul_nonneg (by linarith [hs.2] : 0≤1-s) hlog]

theorem H_bracket_pos : 0<H bracketUpper := by
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hx := bracket_interior
  have hlow : Real.log (1-bracketUpper) = -16*Real.log 2 := by
    rw [show 1-bracketUpper=((2:ℝ)^16)⁻¹ by unfold bracketUpper; ring,
      Real.log_inv,Real.log_pow]
    ring
  have hup : 0≤Real.log (1+bracketUpper) := Real.log_nonneg (by linarith [hx.1])
  have hg : 8*Real.log 2≤g bracketUpper := by unfold g; rw [hlow]; linarith
  have hf := f_le_log_two bracketUpper ⟨hx.1.le,hx.2.le⟩
  have H' := mul_le_mul_of_nonneg_left hg hx.1.le
  have hc : 0<(8*bracketUpper-4)*Real.log 2 := mul_pos (by norm_num [bracketUpper]) hlog
  unfold H
  nlinarith only [hf,H',hc]

theorem H_neg_to_inflection :
    ∀ s ∈ Ioc (0:ℝ) inflection, H s<0 := by
  have hci : inflection∈Ioo (0:ℝ) 1 :=
    ⟨inflection_bounds.1,inflection_bounds.2.trans bracket_interior.2⟩
  have hAnti := H₁_strictAnti_to_inflection inflection hci inflection_sq
  have hH : StrictAntiOn H (Icc (0:ℝ) inflection) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    · intro s hs
      exact (H_hasDerivAt s ⟨by linarith [hs.1],hs.2.trans_lt hci.2⟩).continuousAt.continuousWithinAt
    · intro s hs
      have hi : s∈Ioo (0:ℝ) inflection := by simpa only [interior_Icc] using hs
      exact (H_hasDerivAt s ⟨by linarith [hi.1],hi.2.trans hci.2⟩).hasDerivWithinAt
    · intro s hs
      have hi : s∈Ioo (0:ℝ) inflection := by simpa only [interior_Icc] using hs
      have H := hAnti (show (0:ℝ)∈Icc 0 inflection from ⟨le_rfl,hci.1.le⟩)
        (show s∈Icc 0 inflection from ⟨hi.1.le,hi.2.le⟩) hi.1
      simpa [H₁_zero] using H
  intro s hs
  simpa [H_zero] using
    hH (show (0:ℝ)∈Icc 0 inflection from ⟨le_rfl,hci.1.le⟩)
      (show s∈Icc 0 inflection from ⟨hs.1.le,hs.2⟩) hs.1

private theorem H_mvt {a b : ℝ} (ha : 0≤a) (hb : b<1) (hab : a<b) :
    ∃ s ∈ Ioo a b, H₁ s=(H b-H a)/(b-a) := by
  have hCont : ContinuousOn H (Icc a b) := by
    intro s hs
    have hDomain : s∈Ioo (-1:ℝ) 1 := ⟨by linarith [ha,hs.1],hs.2.trans_lt hb⟩
    exact (H_hasDerivAt s hDomain).continuousAt.continuousWithinAt
  have hDiff : ∀ s ∈ Ioo a b, HasDerivAt H (H₁ s) s := by
    intro s hs
    exact H_hasDerivAt s ⟨by linarith [ha,hs.1],hs.2.trans hb⟩
  exact exists_hasDerivAt_eq_slope H H₁ hab hCont hDiff

/-- Nonnegative H on the increasing-derivative regime forces strict
positive H' from then on by one mean value witness from the inflection. -/
theorem H₁_positive_after_crossing {a s : ℝ}
    (ha : inflection<a) (hxs : a≤s) (hs : s<1) (hHa : 0≤H a) : 0<H₁ s := by
  have hc := inflection_bounds.1
  have hci : inflection∈Ioo (0:ℝ) 1 := ⟨hc,(ha.trans_le hxs).trans hs⟩
  obtain ⟨v,hv,hEq⟩ := H_mvt hc.le (hxs.trans_lt hs) ha
  have Hc := H_neg_to_inflection inflection ⟨hc,le_rfl⟩
  have hv' : 0<H₁ v := by rw [hEq]; exact div_pos (by linarith) (sub_pos.mpr ha)
  have Hmono := H₁_strictMono_after_inflection inflection hci inflection_sq
  exact hv'.trans (Hmono ⟨hv.1.le,hv.2.trans (hxs.trans_lt hs)⟩
    ⟨ha.le.trans hxs,hs⟩ (hv.2.trans_le hxs))

theorem H_strict_rise_after_crossing {a b : ℝ}
    (ha : inflection<a) (hab : a<b) (hb : b<1) (hHa : 0≤H a) : H a<H b := by
  have hA : 0≤a := inflection_bounds.1.le.trans ha.le
  obtain ⟨v,hv,hEq⟩ := H_mvt hA hb hab
  have hp := H₁_positive_after_crossing ha hv.1.le (hv.2.trans hb) hHa
  rw [hEq] at hp
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp hp)

/-- Exact interior zero and global sign pattern; all premises exhausted
by analytic derivatives and 1−2^−16 finite bracket, not an assumed zero. -/
theorem unique_tangent_root :
    ∃ θ∈Ioo inflection bracketUpper, H θ=0 ∧
      (∀ s∈Ioo 0 θ,H s<0) ∧ (∀ s∈Ioo θ 1,0<H s) ∧
      (∀ s∈Ico θ 1,0<H₁ s) := by
  have hbc := inflection_bounds.2
  have hHc := H_neg_to_inflection inflection ⟨inflection_bounds.1,le_rfl⟩
  have hHb := H_bracket_pos
  have hCont : ContinuousOn H (Icc inflection bracketUpper) := by
    intro s hs
    exact (H_hasDerivAt s
      ⟨by linarith [inflection_bounds.1,hs.1],hs.2.trans_lt bracket_interior.2⟩).continuousAt.continuousWithinAt
  have hzMem : (0:ℝ)∈H '' Icc inflection bracketUpper :=
    (intermediate_value_Icc hbc.le hCont)
      (show (0:ℝ)∈Icc (H inflection) (H bracketUpper) from ⟨hHc.le,hHb.le⟩)
  obtain ⟨θ,hθ,hzero⟩ := hzMem
  have hθl : inflection<θ := by
    by_contra! hh
    have E : θ=inflection := le_antisymm hh hθ.1
    rw [E] at hzero
    linarith
  have hθr : θ<bracketUpper := by
    by_contra! hh
    have E : θ=bracketUpper := le_antisymm hθ.2 hh
    rw [E] at hzero
    linarith
  refine ⟨θ,⟨hθl,hθr⟩,hzero,?_,?_,?_⟩
  · intro s hs
    by_cases hsc : s ≤ inflection
    · exact H_neg_to_inflection s ⟨hs.1,hsc⟩
    · by_contra! hn
      have hrise := H_strict_rise_after_crossing (lt_of_not_ge hsc) hs.2
        (hθr.trans bracket_interior.2) hn
      linarith
  · intro s hs
    have hrise := H_strict_rise_after_crossing hθl hs.1 hs.2 (by rw [hzero])
    linarith
  · intro s hs
    exact H₁_positive_after_crossing hθl hs.1 hs.2 (by rw [hzero])

#print axioms ForgettingClassicalEnvelopeRoot.H_bracket_pos
#print axioms ForgettingClassicalEnvelopeRoot.unique_tangent_root
end
end ForgettingClassicalEnvelopeRoot
