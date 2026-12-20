module

public import CostOfForgettingDefs

public import ForgettingClassicalBinaryTent
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! Exact analytic primitives and a derivative-free envelope splice.
Source-stage only. The root/sign/divergence facts that instantiate the
abstract splice are justified separately in the accompanying written
proof, not falsely claimed as checked here. -/
@[expose] public section

namespace ForgettingClassicalEnvelopeCurvature
open Set Real ForgettingClassicalBinaryTent
noncomputable section

def H₁ (s : ℝ) := s*k s-3*g s
def H₂ (s : ℝ) := (4*s^2-2)/(1-s^2)^2
def slopeL (s : ℝ) := g s/(4*s^3)

theorem H_hasDerivAt (s : ℝ) (hs : s∈Ioo (-1:ℝ) 1) :
    HasDerivAt H (H₁ s) s := by
  convert ((hasDerivAt_id s).mul (g_hasDerivAt s hs)).sub ((f_hasDerivAt s hs).const_mul 4)
    using 1
  · rfl
  · unfold H₁
    simp only [id_eq]
    ring

private theorem curvature_denom (s : ℝ) (hs : s∈Ioo (-1:ℝ) 1) : 0<1-s^2 := by
  rw [show 1-s^2=(1+s)*(1-s) by ring]
  exact mul_pos (by linarith [hs.1]) (by linarith [hs.2])

theorem H₁_hasDerivAt (s : ℝ) (hs : s∈Ioo (-1:ℝ) 1) :
    HasDerivAt H₁ (H₂ s) s := by
  have hden := (curvature_denom s hs).ne'
  have hd := (hasDerivAt_const s (1:ℝ)).sub ((hasDerivAt_id s).pow 2)
  have hk := (hasDerivAt_const s (1:ℝ)).div hd hden
  convert ((hasDerivAt_id s).mul hk).sub ((g_hasDerivAt s hs).const_mul 3) using 1
  · rfl
  · unfold H₂ k
    dsimp only [Pi.pow_apply,Pi.sub_apply,Pi.div_apply,Pi.neg_apply,Pi.add_apply,id]
    field_simp [hden]; ring

theorem secantL_hasDerivAt (s : ℝ) (hs : s∈Ioo (-1:ℝ) 1) (h0 : s≠0) :
    HasDerivAt secantL (H s/s^5) s := by
  convert (f_hasDerivAt s hs).div ((hasDerivAt_id s).pow 4) (pow_ne_zero _ h0) using 1
  · rfl
  · unfold H
    dsimp only [Pi.pow_apply,id]
    field_simp [h0]; ring

theorem slopeL_hasDerivAt (s : ℝ) (hs : s∈Ioo (-1:ℝ) 1) (h0 : s≠0) :
    HasDerivAt slopeL (H₁ s/(4*s^4)) s := by
  have hd : 4*s^3≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ h0)
  convert (g_hasDerivAt s hs).div (((hasDerivAt_id s).pow 3).const_mul 4) hd using 1
  · rfl
  · unfold H₁ k
    dsimp only [Pi.pow_apply,id]
    field_simp [h0,(curvature_denom s hs).ne']; ring

theorem tangent_eq_secant (s : ℝ) (hs : s≠0) (hr : H s=0) :
    slopeL s=secantL s := by
  unfold slopeL secantL
  have hE : s*g s=4*f s := sub_eq_zero.mp hr
  calc
    g s/(4*s^3) = (s*g s)/(4*s^4) := by field_simp [hs]
    _ = f s/s^4 := by rw [hE]; field_simp [hs]

theorem curvature_negative_iff (s : ℝ) (hs : s∈Ioo (-1:ℝ) 1) :
    H₂ s<0 ↔ s^2<1/2 := by
  unfold H₂
  rw [div_lt_iff₀ (sq_pos_of_pos (curvature_denom s hs)),zero_mul]
  constructor <;> intro h <;> linarith

/-- Actual decreasing curvature regime, including continuity at zero
and at the inflection. Only the derivative sign is taken on interior. -/
theorem H₁_strictAnti_to_inflection (c : ℝ) (hc : c∈Ioo (0:ℝ) 1)
    (hsq : c^2=1/2) : StrictAntiOn H₁ (Icc (0:ℝ) c) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 c)
  · intro s hs
    exact (H₁_hasDerivAt s ⟨by linarith [hs.1],hs.2.trans_lt hc.2⟩).continuousAt.continuousWithinAt
  · intro s hs
    have hi : s∈Ioo (0:ℝ) c := by simpa only [interior_Icc] using hs
    exact (H₁_hasDerivAt s ⟨by linarith [hi.1],hi.2.trans hc.2⟩).hasDerivWithinAt
  · intro s hs
    have hi : s∈Ioo (0:ℝ) c := by simpa only [interior_Icc] using hs
    apply (curvature_negative_iff s ⟨by linarith [hi.1],hi.2.trans hc.2⟩).mpr
    nlinarith [mul_pos (sub_pos.mpr hi.2) (add_pos hc.1 hi.1)]

/-- Actual increasing regime on the half-open interval: no derivative or
finite slope at one is required. -/
theorem H₁_strictMono_after_inflection (c : ℝ) (hc : c∈Ioo (0:ℝ) 1)
    (hsq : c^2=1/2) : StrictMonoOn H₁ (Ico c (1:ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico c 1)
  · intro s hs
    exact (H₁_hasDerivAt s ⟨by linarith [hc.1,hs.1],hs.2⟩).continuousAt.continuousWithinAt
  · intro s hs
    have hi : s∈Ioo c (1:ℝ) := by simpa only [interior_Ico] using hs
    exact (H₁_hasDerivAt s ⟨by linarith [hc.1,hi.1],hi.2⟩).hasDerivWithinAt
  · intro s hs
    have hi : s∈Ioo c (1:ℝ) := by simpa only [interior_Ico] using hs
    have hx : s∈Ioo (-1:ℝ) 1 := ⟨by linarith [hc.1,hi.1],hi.2⟩
    unfold H₂
    apply div_pos _ (sq_pos_of_pos (curvature_denom s hx))
    nlinarith [mul_pos (sub_pos.mpr hi.1) (by linarith [hc.1,hi.1] : 0<s+c)]


theorem flat_right {cut : ℝ} {D : ℝ → ℝ} (h0 : D cut=0) {x : ℝ} (hx : cut≤x) :
    flatExtend cut D x=D x := by
  unfold flatExtend
  split
  · have he : x=cut := le_antisymm ‹x≤cut› hx
    simp [he,h0]
  · rfl

theorem flat_extend_convex {cut : ℝ} {D : ℝ → ℝ} (hcut : cut∈Icc (0:ℝ) 1)
    (hD : ConvexOn ℝ (Icc cut 1) D) (hn : ∀ x ∈ Icc cut 1,0≤D x) (h0 : D cut=0) :
    ConvexOn ℝ (Icc (0:ℝ) 1) (flatExtend cut D) := by
  refine ⟨convex_Icc _ _,?_⟩
  have cross (x y a b : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1)
      (hx0 : x≤cut) (hy0 : cut<y) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
      flatExtend cut D (a*x+b*y)≤a*flatExtend cut D x+b*flatExtend cut D y := by
    let z := a*x+b*y
    have hyD : y∈Icc cut 1 := ⟨hy0.le,hy.2⟩
    have hny := hn y hyD
    rw [show a*x+b*y=z from rfl,show flatExtend cut D x=0 by simp [flatExtend,hx0],
      flat_right h0 hy0.le,mul_zero,zero_add]
    by_cases hz : z≤cut
    · simpa [flatExtend,hz] using mul_nonneg hb hny
    · let θ := (z-cut)/(y-cut)
      have hd : 0<y-cut := sub_pos.mpr hy0
      have hθ0 : 0≤θ := div_nonneg (sub_nonneg.mpr (le_of_not_ge hz)) hd.le
      have hθb : θ≤b := by
        apply (div_le_iff₀ hd).mpr
        dsimp [z]
        nlinarith [mul_le_mul_of_nonneg_left hx0 ha,congrArg (fun w : ℝ => w*cut) hab]
      have hθ1 : θ≤1 := hθb.trans (by linarith)
      have hzEq : (1-θ)*cut+θ*y=z := by
        unfold θ
        field_simp [hd.ne']; ring
      have H : D z≤θ*D y := by
        have H' := hD.2 (show cut∈Icc cut 1 from ⟨le_rfl,hcut.2⟩) hyD
          (sub_nonneg.mpr hθ1) hθ0 (by ring : 1-θ+θ=1)
        simpa [smul_eq_mul,hzEq,h0] using H'
      rw [flat_right h0 (le_of_not_ge hz)]
      exact H.trans (mul_le_mul_of_nonneg_right hθb hny)
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  by_cases hx0 : x≤cut
  · by_cases hy0 : y≤cut
    · have hxy : a*x+b*y≤cut := by
        nlinarith [mul_le_mul_of_nonneg_left hx0 ha,
          mul_le_mul_of_nonneg_left hy0 hb,congrArg (fun w : ℝ => w*cut) hab]
      simp [flatExtend,hx0,hy0,hxy]
    · exact cross x y a b hx hy hx0 (lt_of_not_ge hy0) ha hb hab
  · by_cases hy0 : y≤cut
    · simpa only [add_comm] using cross y x b a hy hx hy0 (lt_of_not_ge hx0) hb ha (by linarith)
    · have hxy : cut≤a*x+b*y := by
        nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hx0) ha,
          mul_le_mul_of_nonneg_left (le_of_not_ge hy0) hb,congrArg (fun w : ℝ => w*cut) hab]
      rw [flat_right h0 hxy,flat_right h0 (le_of_not_ge hx0),flat_right h0 (le_of_not_ge hy0)]
      exact hD.2 ⟨le_of_not_ge hx0,hx.2⟩ ⟨le_of_not_ge hy0,hy.2⟩ ha hb hab


/-- Explicit convex envelope from a globally supporting line through
the origin meeting a convex right branch. No extremum definition or
numerical root is needed for this reusable provider. -/
theorem envelope_of_supporting_line
    {cut slope : ℝ} {L : ℝ → ℝ} (hc : cut∈Icc (0:ℝ) 1) (hc0 : 0<cut)
    (hslope : 0≤slope) (h0 : L 0=0) (hcontact : L cut=slope*cut)
    (hline : ∀ x∈Icc (0:ℝ) 1, slope*x≤L x)
    (hTail : ConvexOn ℝ (Icc cut 1) L) :
    let E := envelopeCandidate cut slope L
    ConvexOn ℝ (Icc (0:ℝ) 1) E ∧ MonotoneOn E (Icc (0:ℝ) 1) ∧
      (∀ x∈Icc (0:ℝ) 1, E x≤L x) ∧
      ∀ G : ℝ → ℝ, ConvexOn ℝ (Icc (0:ℝ) 1) G →
        (∀ x∈Icc (0:ℝ) 1, G x≤L x) → ∀ x∈Icc (0:ℝ) 1, G x≤E x := by
  let D := fun x => L x-slope*x
  let R := flatExtend cut D
  have hd0 : D cut=0 := by simp [D,hcontact]
  have hdnon (x : ℝ) (hx : x∈Icc cut 1) : 0≤D x :=
    sub_nonneg.mpr (hline x ⟨hc.1.trans hx.1,hx.2⟩)
  have hdconv : ConvexOn ℝ (Icc cut 1) D := by
    refine ⟨hTail.1,?_⟩
    intro x hx y hy a b ha hb hab
    simp only [D,smul_eq_mul]
    have H := hTail.2 hx hy ha hb hab
    simp only [smul_eq_mul] at H
    nlinarith only [H]
  have hR := flat_extend_convex hc hdconv hdnon hd0
  have hR0 : R 0=0 := by simp [R,flatExtend,hc.1]
  have hRnon (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : 0≤R x := by
    by_cases H : x≤cut
    · simp [R,flatExtend,H]
    · rw [show R x = D x from flat_right hd0 (le_of_not_ge H)]
      exact hdnon x ⟨le_of_not_ge H,hx.2⟩
  have hRmono : MonotoneOn R (Icc (0:ℝ) 1) := by
    intro x hx y hy hxy
    by_cases h : y=0
    · have ex : x=0 := le_antisymm (h ▸ hxy) hx.1
      simp [h,ex]
    have hy0 : 0<y := lt_of_le_of_ne hy.1 (fun e => h e.symm)
    let θ := x/y
    have hθ : 0≤θ := div_nonneg hx.1 hy.1
    have hθ1 : θ≤1 := (div_le_iff₀ hy0).mpr (by simpa using hxy)
    have Heq : (1-θ)*(0:ℝ)+θ*y=x := by unfold θ; field_simp [h]; ring
    have H := hR.2 (show (0:ℝ)∈Icc 0 1 by norm_num) hy (sub_nonneg.mpr hθ1) hθ
      (by ring : 1-θ+θ=1)
    have HR : R x≤θ*R y := by
      simp only [smul_eq_mul] at H
      change R ((1-θ)*0+θ*y) ≤ (1-θ)*R 0+θ*R y at H
      rw [Heq,hR0,mul_zero,zero_add] at H
      exact H
    exact HR.trans (by simpa using mul_le_mul_of_nonneg_right hθ1 (hRnon y hy))
  refine ⟨⟨hR.1,?_⟩,?_,?_,?_⟩
  · intro x hx y hy a b ha hb hab
    have H := hR.2 hx hy ha hb hab
    simp only [smul_eq_mul] at H ⊢
    change slope*(a*x+b*y)+R (a*x+b*y)≤a*(slope*x+R x)+b*(slope*y+R y)
    nlinarith only [H]
  · intro x hx y hy hxy
    change slope*x+R x≤slope*y+R y
    exact add_le_add (mul_le_mul_of_nonneg_left hxy hslope) (hRmono hx hy hxy)
  · intro x hx
    change slope*x+R x≤L x
    by_cases H : x≤cut
    · simpa [R,flatExtend,H] using hline x hx
    · rw [show R x=D x from flat_right hd0 (le_of_not_ge H)]
      dsimp [D]; linarith
  · intro G hG hGL x hx
    change G x≤slope*x+R x
    by_cases H : x≤cut
    · let θ := x/cut
      have hθ : 0≤θ := div_nonneg hx.1 hc0.le
      have hθ1 : θ≤1 := (div_le_iff₀ hc0).mpr (by simpa using H)
      have Heq : (1-θ)*(0:ℝ)+θ*cut=x := by unfold θ; field_simp [hc0.ne']; ring
      have hg0 := hGL 0 (by norm_num : (0:ℝ)∈Icc 0 1)
      have hgcut := hGL cut hc
      have HG := hG.2 (show (0:ℝ)∈Icc 0 1 by norm_num) hc (sub_nonneg.mpr hθ1) hθ
        (by ring : 1-θ+θ=1)
      have Hval : G x≤(1-θ)*G 0+θ*G cut := by
        simp only [smul_eq_mul] at HG
        rw [Heq] at HG
        exact HG
      rw [h0] at hg0
      rw [hcontact] at hgcut
      have Hlin := add_le_add (mul_le_mul_of_nonneg_left hg0 (sub_nonneg.mpr hθ1))
        (mul_le_mul_of_nonneg_left hgcut hθ)
      have Rzero : R x=0 := by simp [R,flatExtend,H]
      rw [Rzero,add_zero]
      refine Hval.trans (Hlin.trans_eq ?_)
      unfold θ
      field_simp [hc0.ne']; ring
    · rw [show R x=D x from flat_right hd0 (le_of_not_ge H)]
      simpa [D] using hGL x hx


theorem envelope_bits_convex_mono {C : ℝ → ℝ}
    (hC : ConvexOn ℝ (Icc (0:ℝ) 1) C) (hm : MonotoneOn C (Icc (0:ℝ) 1)) :
    ConvexOn ℝ (Icc (0:ℝ) 1) (bits C) ∧ MonotoneOn (bits C) (Icc (0:ℝ) 1) := by
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · refine ⟨hC.1,?_⟩
    intro x hx y hy a b ha hb hab
    have H := hC.2 hx hy ha hb hab
    simp only [smul_eq_mul] at H
    simp only [bits,smul_eq_mul,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right H hlog.le
  · exact fun _ hx _ hy hxy => div_le_div_of_nonneg_right (hm hx hy hxy) hlog.le

theorem entropy_bound_as_bits (C : ℝ → ℝ) (v entropy : ℝ) (m : ℕ)
    (h : (m:ℝ)*C v≤entropy) : (m:ℝ)*bits C v≤entropy/Real.log 2 := by
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  simpa only [bits,mul_div_assoc] using div_le_div_of_nonneg_right h hlog.le

#print axioms ForgettingClassicalEnvelopeCurvature.H₁_strictAnti_to_inflection
#print axioms ForgettingClassicalEnvelopeCurvature.H₁_strictMono_after_inflection
#print axioms ForgettingClassicalEnvelopeCurvature.H₁_hasDerivAt
#print axioms ForgettingClassicalEnvelopeCurvature.tangent_eq_secant
#print axioms ForgettingClassicalEnvelopeCurvature.envelope_of_supporting_line
#print axioms ForgettingClassicalEnvelopeCurvature.envelope_bits_convex_mono
end
end ForgettingClassicalEnvelopeCurvature
