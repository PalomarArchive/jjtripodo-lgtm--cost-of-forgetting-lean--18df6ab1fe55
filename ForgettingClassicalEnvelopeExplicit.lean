module

public import CostOfForgettingDefs

public import ForgettingClassicalEnvelopeRoot
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Concrete splice. All supporting-line and convex tail premises are
derived from the actual root, not supplied as point regularity axioms.
Staged only: no Lean replay or verification claim. -/
@[expose] public section

namespace ForgettingClassicalEnvelopeExplicit
open Real Set ForgettingClassicalBinaryTent ForgettingClassicalEnvelopeCurvature
  ForgettingClassicalEnvelopeRoot
noncomputable section


theorem fourthRoot_pow_four {v : ℝ} (hv : 0≤v) : (fourthRoot v)^4=v := by
  unfold fourthRoot
  rw [show (Real.sqrt (Real.sqrt v))^4 = ((Real.sqrt (Real.sqrt v))^2)^2 by ring,
    Real.sq_sqrt (Real.sqrt_nonneg v),Real.sq_sqrt hv]

theorem fourthRoot_fourth {s : ℝ} (hs : 0≤s) : fourthRoot (s^4)=s := by
  unfold fourthRoot
  rw [show s^4=(s^2)^2 by ring,Real.sqrt_sq (sq_nonneg s),Real.sqrt_sq hs]

theorem fourthRoot_mono : Monotone fourthRoot :=
  fun _ _ h => Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)

theorem fourthRoot_unit {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) : fourthRoot v∈Ioo (0:ℝ) 1 := by
  have h0 : 0<fourthRoot v := Real.sqrt_pos.2 (Real.sqrt_pos.2 hv.1)
  refine ⟨h0,?_⟩
  by_contra! h
  have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) h 4
  rw [fourthRoot_pow_four hv.1.le] at H
  linarith [hv.2]

theorem L_continuous : Continuous L :=
  f_continuous.comp (Real.continuous_sqrt.comp Real.continuous_sqrt)

theorem L_zero : L 0=0 := by simp [L,fourthRoot,f_zero]

theorem f_one : f 1=Real.log 2 := by unfold f; norm_num
theorem L_one : L 1=Real.log 2 := by simp [L,fourthRoot,f_one]

theorem L_hasDerivAt (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) :
    HasDerivAt L (slopeL (fourthRoot v)) v := by
  have hR := fourthRoot_unit hv
  have hS : 0<Real.sqrt v := Real.sqrt_pos.2 hv.1
  have hInner := Real.hasDerivAt_sqrt hv.1.ne'
  have hOuter := (Real.hasDerivAt_sqrt hS.ne').comp v hInner
  have hFour : HasDerivAt fourthRoot (1/(4*(fourthRoot v)^3)) v := by
    convert hOuter using 1
    · rfl
    · have he : (fourthRoot v)^2=Real.sqrt v := Real.sq_sqrt (Real.sqrt_nonneg _)
      rw [← he,Real.sqrt_sq hR.1.le]
      change 1/(4*(fourthRoot v)^3) =
        (1/(2*fourthRoot v))*(1/(2*(fourthRoot v)^2))
      field_simp [hR.1.ne']; ring
  convert (f_hasDerivAt (fourthRoot v) ⟨by linarith [hR.1],hR.2⟩).comp v hFour using 1
  · rfl
  · unfold slopeL
    rw [mul_one_div]

theorem f_nonnegative {s : ℝ} (hs : s∈Ico (0:ℝ) 1) : 0≤f s := by
  have H : MonotoneOn f (Icc (0:ℝ) s) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) f_continuous.continuousOn
    · intro x hx
      have hi : x∈Ioo (0:ℝ) s := by simpa only [interior_Icc] using hx
      exact (f_hasDerivAt x ⟨by linarith [hi.1],hi.2.trans hs.2⟩).hasDerivWithinAt
    · intro x hx
      have hi : x∈Ioo (0:ℝ) s := by simpa only [interior_Icc] using hx
      have h₁ := Real.log_nonneg (show (1:ℝ)≤1+x by linarith [hi.1])
      have h₂ := Real.log_nonpos (by linarith [hi.2,hs.2] : 0≤1-x)
        (by linarith [hi.1] : 1-x≤1)
      unfold g
      linarith
  simpa only [f_zero] using H ⟨le_rfl,hs.1⟩ ⟨hs.1,le_rfl⟩ hs.1

/-- The unique root is furnished independently. Only its proved sign
pattern is used in this tail/secant theorem; no assumed regularity. -/
theorem concrete_secant_min {θ s : ℝ} (hθ : θ∈Ioo (0:ℝ) 1)
    (hneg : ∀ x∈Ioo 0 θ,H x<0) (hpos : ∀ x∈Ioo θ 1,0<H x)
    (hs : s∈Ioc (0:ℝ) 1) : secantL θ≤secantL s := by
  have hCont {l r : ℝ} (hl : 0<l) :
      ContinuousOn secantL (Icc l r) := by
    unfold secantL
    exact f_continuous.continuousOn.div (continuous_id.pow 4).continuousOn
      (fun x hx => pow_ne_zero _ (hl.trans_le hx.1).ne')
  by_cases h : s≤θ
  · have hA : AntitoneOn secantL (Icc s θ) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (hCont hs.1)
      · intro x hx
        have hi : x∈Ioo s θ := by simpa only [interior_Icc] using hx
        exact (secantL_hasDerivAt x ⟨by linarith [hs.1,hi.1],hi.2.trans hθ.2⟩
          (hs.1.trans hi.1).ne').hasDerivWithinAt
      · intro x hx
        have hi : x∈Ioo s θ := by simpa only [interior_Icc] using hx
        exact div_nonpos_of_nonpos_of_nonneg
          (hneg x ⟨hs.1.trans hi.1,hi.2⟩).le (pow_nonneg (hs.1.trans hi.1).le _)
    exact hA ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  · have hle : θ≤s := le_of_not_ge h
    have hM : MonotoneOn secantL (Icc θ s) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (hCont hθ.1)
      · intro x hx
        have hi : x∈Ioo θ s := by simpa only [interior_Icc] using hx
        exact (secantL_hasDerivAt x ⟨by linarith [hθ.1,hi.1],hi.2.trans_le hs.2⟩
          (hθ.1.trans hi.1).ne').hasDerivWithinAt
      · intro x hx
        have hi : x∈Ioo θ s := by simpa only [interior_Icc] using hx
        exact div_nonneg (hpos x ⟨hi.1,hi.2.trans_le hs.2⟩).le (pow_nonneg (hθ.1.trans hi.1).le _)
    exact hM ⟨le_rfl,hle⟩ ⟨hle,le_rfl⟩ hle

theorem concrete_tail_convex {θ : ℝ} (hθ : θ∈Ioo (0:ℝ) 1)
    (hder : ∀ s∈Ico θ 1,0<H₁ s) : ConvexOn ℝ (Icc (θ^4) 1) L := by
  have hw : 0<θ^4 := pow_pos hθ.1 _
  have hmono : MonotoneOn slopeL (Ico θ 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico _ _)
    · intro s hs
      exact (slopeL_hasDerivAt s ⟨by linarith [hθ.1,hs.1],hs.2⟩
        (hθ.1.trans_le hs.1).ne').continuousAt.continuousWithinAt
    · intro s hs
      have hi : s∈Ioo θ (1:ℝ) := by simpa only [interior_Ico] using hs
      exact (slopeL_hasDerivAt s ⟨by linarith [hθ.1,hi.1],hi.2⟩
        (hθ.1.trans hi.1).ne').hasDerivWithinAt
    · intro s hs
      have hi : s∈Ioo θ (1:ℝ) := by simpa only [interior_Ico] using hs
      exact div_nonneg (hder s ⟨hi.1.le,hi.2⟩).le (mul_nonneg (by norm_num)
        (pow_nonneg (hθ.1.trans hi.1).le _))
  have hI (x : ℝ) (hx : x∈interior (Icc (θ^4) (1:ℝ))) : x∈Ioo (θ^4) (1:ℝ) := by
    simpa only [interior_Icc] using hx
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) L_continuous.continuousOn
  · intro x hx
    have h := hI x hx
    exact (L_hasDerivAt x ⟨hw.trans h.1,h.2⟩).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hx' := hI x hx
    have hy' := hI y hy
    have Hx : x∈Ioo (0:ℝ) 1 := ⟨hw.trans hx'.1,hx'.2⟩
    have Hy : y∈Ioo (0:ℝ) 1 := ⟨hw.trans hy'.1,hy'.2⟩
    rw [(L_hasDerivAt x Hx).deriv,(L_hasDerivAt y Hy).deriv]
    apply hmono _ _ (fourthRoot_mono hxy)
    · exact ⟨by simpa [fourthRoot_fourth hθ.1.le] using fourthRoot_mono hx'.1.le,
        (fourthRoot_unit Hx).2⟩
    · exact ⟨by simpa [fourthRoot_fourth hθ.1.le] using fourthRoot_mono hy'.1.le,
        (fourthRoot_unit Hy).2⟩

theorem supporting_line_for_root {θ : ℝ} (hθ : θ∈Ioo (0:ℝ) 1)
    (hneg : ∀ x∈Ioo 0 θ,H x<0) (hpos : ∀ x∈Ioo θ 1,0<H x) :
    ∀ v∈Icc (0:ℝ) 1, secantL θ*v≤L v := by
  intro v hv
  by_cases h0 : v=0
  · simp [h0,L_zero]
  let s := fourthRoot v
  have hposv : 0<v := lt_of_le_of_ne hv.1 (fun h => h0 h.symm)
  have hs : s∈Ioc (0:ℝ) 1 := ⟨Real.sqrt_pos.2 (Real.sqrt_pos.2 hposv),
    by
      have hm : fourthRoot v ≤ fourthRoot 1 := fourthRoot_mono hv.2
      rw [show fourthRoot 1 = 1 by simp [fourthRoot]] at hm
      exact hm⟩
  have H := mul_le_mul_of_nonneg_right (concrete_secant_min hθ hneg hpos hs) hv.1
  have he : s^4=v := fourthRoot_pow_four hv.1
  have hE : secantL s*v=f s := by
    unfold secantL
    rw [he]
    field_simp [h0]
  rw [hE] at H
  exact H

/-- Complete concrete nats envelope, with exact tangent and endpoints.
This theorem has no root/convex-tail/regular-point assumption. -/
theorem concrete_lower_envelope :
    ∃ θ∈Ioo (0:ℝ) 1, H θ=0 ∧
      (∀ s∈Ioo (0:ℝ) 1, H s=0 → s=θ) ∧
      let cut := θ^4
      let k := secantL θ
      let C := envelopeCandidate cut k L
      HasDerivAt L k cut ∧ C 0=0 ∧ C 1=Real.log 2 ∧
      ConvexOn ℝ (Icc (0:ℝ) 1) C ∧ MonotoneOn C (Icc (0:ℝ) 1) ∧
      (∀ x∈Icc (0:ℝ) 1,C x≤L x) ∧
      ∀ G,ConvexOn ℝ (Icc (0:ℝ) 1) G →
        (∀ x∈Icc (0:ℝ) 1,G x≤L x)→∀ x∈Icc (0:ℝ) 1,G x≤C x := by
  obtain ⟨θ,hθ,hroot,hneg,hpos,hder⟩ := unique_tangent_root
  have hu : θ∈Ioo (0:ℝ) 1 :=
    ⟨inflection_bounds.1.trans hθ.1,hθ.2.trans bracket_interior.2⟩
  have hw0 : 0<θ^4 := pow_pos hu.1 _
  have hw1 : θ^4<1 := by
    have h := pow_lt_pow_left₀ hu.2 hu.1.le (by decide : 4≠0)
    simpa using h
  have hsl : 0≤secantL θ :=
    div_nonneg (f_nonnegative ⟨hu.1.le,hu.2⟩) hw0.le
  have htouch : L (θ^4)=secantL θ*(θ^4) := by
    unfold L secantL
    rw [fourthRoot_fourth hu.1.le]
    exact (div_mul_cancel₀ _ hw0.ne').symm
  refine ⟨θ,hu,hroot,?_,?_,?_,?_,?_⟩
  · intro s hs he
    rcases lt_trichotomy s θ with h | rfl | h
    · exact False.elim ((ne_of_lt (hneg s ⟨hs.1,h⟩)) he)
    · rfl
    · exact False.elim ((ne_of_gt (hpos s ⟨h,hs.2⟩)) he)
  · simpa [fourthRoot_fourth hu.1.le,tangent_eq_secant θ hu.1.ne' hroot] using
      L_hasDerivAt (θ^4) ⟨hw0,hw1⟩
  · simp [envelopeCandidate,flatExtend,hw0.le]
  · simp only [envelopeCandidate,flatExtend,not_le.mpr hw1,ite_false,L_one,mul_one]
    ring
  · exact envelope_of_supporting_line ⟨hw0.le,hw1.le⟩ hw0 hsl L_zero htouch
      (supporting_line_for_root hu hneg hpos) (concrete_tail_convex hu hder)

#print axioms ForgettingClassicalEnvelopeExplicit.concrete_secant_min
#print axioms ForgettingClassicalEnvelopeExplicit.concrete_tail_convex
#print axioms ForgettingClassicalEnvelopeExplicit.concrete_lower_envelope
end
end ForgettingClassicalEnvelopeExplicit
