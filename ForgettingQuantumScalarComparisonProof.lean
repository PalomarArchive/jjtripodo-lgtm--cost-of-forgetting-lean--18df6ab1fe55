module

public import ForgettingQuantumScalarPrimitivesProof
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Ring

@[expose] public section

open Set

namespace ForgettingQuantum
namespace ScalarComparisonProof
open ScalarPrimitivesProof

theorem compensatedDerivativeComparison {G P dG dP : ℝ → ℝ}
    (hG : ContinuousOn G (Icc (0:ℝ) 1)) (hP : ContinuousOn P (Icc (0:ℝ) 1))
    (hdG : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt G (dG x) x)
    (hdP : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt P (dP x) x)
    (hh : ∀ x ∈ Ioo (0:ℝ) 1, dP x ≤ dG x) : P 1-P 0 ≤ G 1-G 0 := by
  have hd (x : ℝ) (hx : x ∈ interior (Icc (0:ℝ) 1)) :
      HasDerivAt (fun u => G u-P u) (dG x-dP x) x := by
    rw [interior_Icc] at hx
    exact (hdG x hx).sub (hdP x hx)
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) 1) (hG.sub hP)
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      change 0 ≤ deriv (fun u => G u-P u) x
      rw [(hd x hx).deriv]
      rw [interior_Icc] at hx
      exact sub_nonneg.mpr (hh x hx))
  have h01 : G 0-P 0 ≤ G 1-P 1 :=
    hm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  linarith only [h01]

theorem J_eq_binary_shape {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    J s = ((1+s)*Real.log (1+s)+(1-s)*Real.log (1-s))/2 := by
  have hp := denominator_pos hs hs' (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  have hp₁ : 1+s ≠ 0 := by simpa using hp.1.ne'
  have hp₂ : 1-s ≠ 0 := by simpa using hp.2.1.ne'
  have hr : 1-s^2 = (1+s)*(1-s) := by ring
  unfold J h
  simp only [mul_one]
  rw [hr, Real.log_mul hp₁ hp₂]
  ring

theorem takeScalarCharge {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (a b c : ℝ) (G dG : ℝ → ℝ) (hG : ContinuousOn G (Icc (0:ℝ) 1))
    (hdG : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivAt G (dG u) u)
    (hstep : ∀ u ∈ Ioo (0:ℝ) 1,
      a*((1-u)/r s u) - b*((1-u)/(r s u)^2) +
        c*((1-u)*u^2/(r s u)^2) ≤ dG u) :
    a*(J s/s^2) - b*(h s 1/(2*s)) + c*(L s/s^4) ≤ G 1-G 0 := by
  let P := fun u => a*A s u - b*B s u + c*H s u
  let dP := fun u => a*((1-u)/r s u) - b*((1-u)/(r s u)^2) +
    c*((1-u)*u^2/(r s u)^2)
  have hd (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : HasDerivAt P (dP u) u :=
    (((ADeriv hs hs' hu).const_mul a).sub ((BDeriv hs hs' hu).const_mul b)).add
      ((HDeriv hs hs' hu).const_mul c)
  have hP : ContinuousOn P (Icc (0:ℝ) 1) :=
    fun u hu => (hd u hu).continuousAt.continuousWithinAt
  have hh := compensatedDerivativeComparison hG hP hdG
    (fun u hu => hd u ⟨hu.1.le,hu.2.le⟩) hstep
  obtain ⟨ha,hb,hc⟩ := endpoints_zero s
  obtain ⟨ha',hb',hc'⟩ := endpoints_one hs
  simpa only [P, ha, hb, hc, ha', hb', hc', mul_zero, sub_zero, add_zero] using hh

#print axioms compensatedDerivativeComparison
#print axioms J_eq_binary_shape
#print axioms takeScalarCharge

end ScalarComparisonProof
end ForgettingQuantum

