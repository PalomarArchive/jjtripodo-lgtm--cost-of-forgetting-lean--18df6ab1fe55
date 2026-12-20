module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section
namespace ForgettingQuantum

/-- The scalar primitive avoids an integration-by-parts endpoint. -/
@[expose] noncomputable def klPrimitive (p q u : ℝ) : ℝ :=
  p * Real.log (q+u*(p-q)) + (1-u)*(p-q)

theorem klWeight_pos (p q u : ℝ) (hp : 0 ≤ p) (hq : 0 < q)
    (hu₀ : 0 ≤ u) (hu₁ : u < 1) : 0 < q+u*(p-q) := by
  have a := mul_pos (sub_pos.mpr hu₁) hq
  have b := mul_nonneg hu₀ hp
  nlinarith only [a,b]

theorem klPrimitive_deriv (p q u : ℝ) (h : 0 < q+u*(p-q)) :
    HasDerivAt (klPrimitive p q) ((1-u)*(p-q)^2/(q+u*(p-q))) u := by
  let d := p-q
  have hn : q+u*d ≠ 0 := ne_of_gt h
  have hw : HasDerivAt (fun x : ℝ => q+x*d) d u := by
    have e := (hasDerivAt_const u q).add ((hasDerivAt_id u).mul_const d)
    change HasDerivAt (fun x : ℝ => q+x*d) (0+1*d) u at e
    simpa only [one_mul,zero_add] using e
  have hl := (Real.hasDerivAt_log hn).comp u hw
  have hm := ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)).mul_const d
  have he := (hl.const_mul p).add hm
  change HasDerivAt (klPrimitive p q)
    (p*((q+u*d)⁻¹*d)+(0-1)*d) u at he
  convert he using 1
  change (1-u)*d^2/(q+u*d) = _
  field_simp [hn]
  dsimp [d]
  ring

#print axioms klPrimitive_deriv
theorem klPrimitive_endpoint_sub (p q : ℝ) :
    klPrimitive p q 1 - klPrimitive p q 0 =
      p * (Real.log p - Real.log q) - (p-q) := by
  have he : q+1*(p-q)=p := by ring
  unfold klPrimitive
  rw [he, zero_mul, add_zero, sub_zero, one_mul]
  ring

end ForgettingQuantum
