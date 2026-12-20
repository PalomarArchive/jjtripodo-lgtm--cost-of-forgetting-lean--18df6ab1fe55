module

public import ForgettingClassicalEnvelopeExplicit
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Source-only analytic combination for CLASSICAL_CONVERSE.md (2)+(3).
First/second cost lemmas, and the squared-bias profile's independently
derived convexity/monotonicity, are inputs. No endpoint variance is used. -/
@[expose] public section

namespace ForgettingClassicalBinaryCombination
open Set ForgettingClassicalBinaryTent ForgettingClassicalEnvelopeExplicit
noncomputable section

def sqProfile (x : ℝ) := f (Real.sqrt x)

theorem amgm_sqrt_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x*y) ≤ (x+y)/2 := by
  have hm := Real.sq_sqrt (mul_nonneg hx hy)
  have hS := Real.sqrt_nonneg (x*y)
  have hA : 0 ≤ (x+y)/2 := by positivity
  by_contra! h
  nlinarith only [hm, sq_nonneg (x-y), mul_pos (sub_pos.mpr h)
    (show 0 < Real.sqrt (x*y)+(x+y)/2 by linarith)]

/-- Product form W = l*x*y keeps all degenerate cases: no division
and no assumed positive retention. Here L is the actual fourth-root curve. -/
theorem combined_binary_cost
    (C : ℝ → ℝ) (hC : ConvexOn ℝ (Icc (0:ℝ) 1) C) (hCzero : C 0=0)
    (hminor : ∀ v ∈ Icc (0:ℝ) 1, C v ≤ L v)
    (hconv : ConvexOn ℝ (Icc (0:ℝ) 1) sqProfile)
    (hmono : MonotoneOn sqProfile (Icc (0:ℝ) 1))
    {l x y A B : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1)
    (hA : l*sqProfile x ≤ A) (hB : l*sqProfile y ≤ B) :
    2*C (l*(x*y)) ≤ A+B := by
  have hxy : x*y ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hx.1 hy.1,by simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hx.2 hy.1).trans (by simpa only [one_mul] using hy.2)⟩
  have hmid : (x+y)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩
  have hgm := amgm_sqrt_mul hx.1 hy.1
  have hroot : Real.sqrt (x*y) ∈ Icc (0:ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, hgm.trans hmid.2⟩
  have hj := hconv.2 hx hy (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)+(1/2)=1)
  simp only [smul_eq_mul] at hj
  rw [show (1/2:ℝ)*x+(1/2:ℝ)*y=(x+y)/2 by ring] at hj
  have hprof : L (x*y) = sqProfile (Real.sqrt (x*y)) := rfl
  have hsum : 2*L (x*y) ≤ sqProfile x+sqProfile y := by
    rw [hprof]
    linarith only [hj,hmono hroot hmid hgm]
  have hc := hC.2 (show (0:ℝ) ∈ Icc 0 1 by norm_num) hxy
    (sub_nonneg.mpr hl.2) hl.1 (by ring : 1-l+l=1)
  have hc' : C (l*(x*y)) ≤ l*C (x*y) := by
    simpa [smul_eq_mul,hCzero] using hc
  calc
    2*C (l*(x*y)) ≤ 2*(l*C (x*y)) := mul_le_mul_of_nonneg_left hc' (by norm_num)
    _ ≤ 2*(l*L (x*y)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hminor _ hxy) hl.1) (by norm_num)
    _ ≤ l*(sqProfile x+sqProfile y) := by
      rw [show 2*(l*L (x*y))=l*(2*L (x*y)) by ring]
      exact mul_le_mul_of_nonneg_left hsum hl.1
    _ ≤ A+B := by rw [mul_add]; exact add_le_add hA hB

#print axioms amgm_sqrt_mul
#print axioms combined_binary_cost
end
end ForgettingClassicalBinaryCombination
