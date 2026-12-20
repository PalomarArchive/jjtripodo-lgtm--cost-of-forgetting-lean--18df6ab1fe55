module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Ring

@[expose] public section

open Set

namespace ForgettingQuantum
namespace ScalarPrimitivesProof

noncomputable section

def r (s u : ℝ) : ℝ := 1-s^2*u^2

def h (s u : ℝ) : ℝ :=
  (Real.log (1+s*u) - Real.log (1-s*u))/2

def A (s u : ℝ) : ℝ := h s u / s + Real.log (r s u)/(2*s^2)
def B (s u : ℝ) : ℝ := h s u/(2*s) + u*(1-u)/(2*r s u)
def H (s u : ℝ) : ℝ := (B s u-A s u)/s^2

def J (s : ℝ) : ℝ := s*h s 1 + Real.log (1-s^2)/2
def L (s : ℝ) : ℝ := s*h s 1/2 - J s

theorem denominator_pos {s u : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hu : u ∈ Icc (0:ℝ) 1) : 0 < 1+s*u ∧ 0 < 1-s*u ∧ 0 < r s u := by
  have hsu : 0 ≤ s*u := mul_nonneg hs.le hu.1
  have hle : s*u ≤ s := mul_le_of_le_one_right hs.le hu.2
  have h₁ : 0 < 1+s*u := by linarith only [hsu]
  have h₂ : 0 < 1-s*u := by linarith only [hle, hs']
  have hr : r s u = (1+s*u)*(1-s*u) := by unfold r; ring
  refine ⟨h₁,h₂,?_⟩
  rw [hr]
  exact mul_pos h₁ h₂

theorem rDeriv (s u : ℝ) : HasDerivAt (r s) (-2*s^2*u) u := by
  have hx := (hasDerivAt_id u).pow 2
  have hd := (hasDerivAt_const u (1:ℝ)).sub (hx.const_mul (s^2))
  convert hd using 1
  · rfl
  · change -2*s^2*u = 0-s^2*(2*u^(2-1)*1)
    ring

theorem hDeriv {s u : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hu : u ∈ Icc (0:ℝ) 1) : HasDerivAt (h s) (s/r s u) u := by
  have hp := denominator_pos hs hs' hu
  have d1 : HasDerivAt (fun x : ℝ => 1+s*x) s u := by
    convert (hasDerivAt_const u (1:ℝ)).add ((hasDerivAt_id u).const_mul s) using 1
    · rfl
    · ring
  have d2 : HasDerivAt (fun x : ℝ => 1-s*x) (-s) u := by
    convert (hasDerivAt_const u (1:ℝ)).sub ((hasDerivAt_id u).const_mul s) using 1
    · rfl
    · ring
  have l1 := (Real.hasDerivAt_log hp.1.ne').comp u d1
  have l2 := (Real.hasDerivAt_log hp.2.1.ne').comp u d2
  convert ((l1.sub l2).div_const (2:ℝ)) using 1
  · rfl
  · unfold r
    have hn : 1-s^2*u^2 ≠ 0 := hp.2.2.ne'
    field_simp [hp.1.ne', hp.2.1.ne', hn]; ring

theorem ADeriv {s u : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hu : u ∈ Icc (0:ℝ) 1) :
    HasDerivAt (A s) ((1-u)/r s u) u := by
  have hp := denominator_pos hs hs' hu
  have hl := (Real.hasDerivAt_log hp.2.2.ne').comp u (rDeriv s u)
  convert ((hDeriv hs hs' hu).div_const s).add (hl.div_const (2*s^2)) using 1
  · rfl
  · field_simp [hs.ne', hp.2.2.ne']; ring

theorem BDeriv {s u : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hu : u ∈ Icc (0:ℝ) 1) :
    HasDerivAt (B s) ((1-u)/(r s u)^2) u := by
  have hp := denominator_pos hs hs' hu
  have d1 := (hasDerivAt_id u).mul ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u))
  have d2 := (rDeriv s u).const_mul (2:ℝ)
  have dq := d1.div d2 (mul_ne_zero (show (2:ℝ) ≠ 0 from two_ne_zero) hp.2.2.ne')
  convert ((hDeriv hs hs' hu).div_const (2*s)).add dq using 1
  · rfl
  · change (1-u)/(r s u)^2 = (s/(r s u))/(2*s) + ((1*(1-u)+u*(0-1))*(2*r s u) - (u*(1-u))*(2*(-2*s^2*u)))/(2*r s u)^2
    have hn : 1-s^2*u^2 ≠ 0 := hp.2.2.ne'
    unfold r
    field_simp [hs.ne', hn]; ring

theorem HDeriv {s u : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hu : u ∈ Icc (0:ℝ) 1) :
    HasDerivAt (H s) ((1-u)*u^2/(r s u)^2) u := by
  have hp := denominator_pos hs hs' hu
  convert (((BDeriv hs hs' hu).sub (ADeriv hs hs' hu)).div_const (s^2)) using 1
  · rfl
  · have hn : 1-s^2*u^2 ≠ 0 := hp.2.2.ne'
    unfold r
    field_simp [hs.ne', hn]; ring

theorem endpoints_zero (s : ℝ) : A s 0 = 0 ∧ B s 0 = 0 ∧ H s 0 = 0 := by
  simp [A, B, H, h, r]

theorem endpoints_one {s : ℝ} (hs : 0 < s) :
    A s 1 = J s/s^2 ∧ B s 1 = h s 1/(2*s) ∧ H s 1 = L s/s^4 := by
  have ha : A s 1 = J s/s^2 := by
    simp only [A, J, r, one_pow, mul_one]
    field_simp [hs.ne']
  have hb : B s 1 = h s 1/(2*s) := by simp [B]
  refine ⟨ha,hb,?_⟩
  rw [H, ha, hb]
  unfold L
  field_simp [hs.ne']

#print axioms denominator_pos
#print axioms rDeriv
#print axioms hDeriv
#print axioms ADeriv
#print axioms BDeriv
#print axioms HDeriv
#print axioms endpoints_zero
#print axioms endpoints_one

end

end ScalarPrimitivesProof
end ForgettingQuantum

