module

public import ForgettingClassicalBinaryCombination
public import Mathlib.Analysis.Convex.Deriv

/-! Source-only squared-bias profile proof via increasing curvature.
Uses the exact derivatives from BinaryTent, not a power-series gap. -/
@[expose] public section

namespace ForgettingClassicalBinaryCombination
open Set ForgettingClassicalBinaryTent ForgettingClassicalEnvelopeExplicit
noncomputable section

private theorem denom_pos {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : 0 < 1-x^2 := by
  rw [show 1-x^2=(1-x)*(1+x) by ring]
  exact mul_pos (sub_pos.mpr hx.2) (by linarith [hx.1])

private theorem curvature_mono : MonotoneOn k (Ico (0:ℝ) 1) := by
  intro x hx y hy hxy
  unfold k
  apply (div_le_div_iff₀ (denom_pos hx) (denom_pos hy)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx.1 hy.1)]

/-- Direct averaged-curvature inequality g(s) ≤ s k(s). -/
private theorem slopeNumerator_nonneg {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) :
    0 ≤ s*k s-g s := by
  let F := fun x : ℝ => x*k s-g x
  have hd (x : ℝ) (hx : x ∈ Icc (0:ℝ) s) : HasDerivAt F (k s-k x) x := by
    have hd' := ((hasDerivAt_id x).mul_const (k s)).sub
      (g_hasDerivAt x ⟨by linarith [hx.1],hx.2.trans_lt hs.2⟩)
    convert hd' using 1
    · funext y; rfl
    · simp only [one_mul]
  have hm : MonotoneOn F (Icc (0:ℝ) s) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have h := interior_subset hx
      exact sub_nonneg.mpr (curvature_mono ⟨h.1,h.2.trans_lt hs.2⟩ hs h.2)
  simpa [F,g] using hm ⟨le_rfl,hs.1⟩ ⟨hs.1,le_rfl⟩ hs.1

def sqProfileSlope (s : ℝ) := g s/(2*s)

private theorem slope_hasDerivAt {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt sqProfileSlope ((s*k s-g s)/(2*s^2)) s := by
  have hn : 2*s ≠ 0 := mul_ne_zero (by norm_num) hs.1.ne'
  unfold sqProfileSlope
  convert (g_hasDerivAt s ⟨by linarith [hs.1],hs.2⟩).div
    ((hasDerivAt_id s).const_mul 2) hn using 1
  · rfl
  · simp only [id_eq]
    field_simp [hs.1.ne']

private theorem slope_mono : MonotoneOn sqProfileSlope (Ioo (0:ℝ) 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
  · exact fun s hs => (slope_hasDerivAt hs).continuousAt.continuousWithinAt
  · exact fun s hs => (slope_hasDerivAt (interior_subset hs)).hasDerivWithinAt
  · intro s hs
    have h := interior_subset hs
    exact div_nonneg (slopeNumerator_nonneg ⟨h.1.le,h.2⟩)
      (mul_nonneg (by norm_num) (sq_nonneg s))

private theorem sqrt_open_unit {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    Real.sqrt x ∈ Ioo (0:ℝ) 1 := by
  refine ⟨Real.sqrt_pos.2 hx.1,?_⟩
  by_contra! h
  have hsq := Real.sq_sqrt hx.1.le
  nlinarith only [hsq,hx.2,mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ Real.sqrt x+1 by positivity)]

theorem sqProfile_hasDerivAt {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt sqProfile (sqProfileSlope (Real.sqrt x)) x := by
  have hs := sqrt_open_unit hx
  convert (f_hasDerivAt (Real.sqrt x) ⟨by linarith [hs.1],hs.2⟩).comp x
      (Real.hasDerivAt_sqrt hx.1.ne') using 1
  · rfl
  · unfold sqProfileSlope
    rw [mul_one_div]

theorem sqProfile_continuous : Continuous sqProfile :=
  f_continuous.comp Real.continuous_sqrt

theorem sqProfile_convexOn : ConvexOn ℝ (Icc (0:ℝ) 1) sqProfile := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) sqProfile_continuous.continuousOn
  · intro x hx
    have h : x ∈ Ioo (0:ℝ) 1 := by simpa only [interior_Icc] using hx
    exact (sqProfile_hasDerivAt h).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hX : x ∈ Ioo (0:ℝ) 1 := by simpa only [interior_Icc] using hx
    have hY : y ∈ Ioo (0:ℝ) 1 := by simpa only [interior_Icc] using hy
    rw [(sqProfile_hasDerivAt hX).deriv,(sqProfile_hasDerivAt hY).deriv]
    exact slope_mono (sqrt_open_unit hX) (sqrt_open_unit hY) (Real.sqrt_le_sqrt hxy)

theorem sqProfile_monotoneOn : MonotoneOn sqProfile (Icc (0:ℝ) 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) sqProfile_continuous.continuousOn
  · intro x hx
    have h : x ∈ Ioo (0:ℝ) 1 := by simpa only [interior_Icc] using hx
    exact (sqProfile_hasDerivAt h).hasDerivWithinAt
  · intro x hx
    have h : x ∈ Ioo (0:ℝ) 1 := by simpa only [interior_Icc] using hx
    have s := sqrt_open_unit h
    have hp := Real.log_nonneg (show 1 ≤ 1+Real.sqrt x by linarith [s.1])
    have hn := Real.log_nonpos (by linarith [s.2] : 0 ≤ 1-Real.sqrt x)
      (by linarith [s.1] : 1-Real.sqrt x ≤ 1)
    exact div_nonneg (by unfold g; linarith) (by positivity)

theorem combined_binary_cost_exact_profile
    (C : ℝ → ℝ) (hC : ConvexOn ℝ (Icc (0:ℝ) 1) C) (hCzero : C 0=0)
    (hminor : ∀ v ∈ Icc (0:ℝ) 1, C v ≤ L v)
    {l x y A B : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1)
    (hA : l*sqProfile x ≤ A) (hB : l*sqProfile y ≤ B) :
    2*C (l*(x*y)) ≤ A+B :=
  combined_binary_cost C hC hCzero hminor sqProfile_convexOn sqProfile_monotoneOn hl hx hy hA hB

#print axioms sqProfile_convexOn
#print axioms sqProfile_monotoneOn
#print axioms combined_binary_cost_exact_profile
end
end ForgettingClassicalBinaryCombination
