module

public import ForgettingClassicalFinitePath
public import Mathlib.Tactic.Ring

/-! Finite weighted endpoint moment argument. No conditioning quotient
on zero-mass atoms; tower equations are multiplied by the mass. -/
@[expose] public section

namespace ForgettingClassicalEndpointJensen
open Finset
open scoped BigOperators
noncomputable section
variable {A C Z E : Type*} [Fintype A] [Fintype C] [Fintype Z] [Fintype E]

/-- Conditional Jensen in mass-weighted form, including empty strata. -/
theorem conditional_square (p D : A → E → ℝ) (pA F : A → ℝ)
    (hp : ∀ a e,0≤p a e)
    (hmass : ∀ a, ∑ e,p a e=pA a)
    (hmean : ∀ a, ∑ e,p a e*D a e=pA a*F a) :
    (∑ a,pA a*(F a)^2) ≤ ∑ a,∑ e,p a e*(D a e)^2 := by
  apply Finset.sum_le_sum
  intro a _
  have h0 : 0≤∑ e,p a e*(D a e-F a)^2 :=
    Finset.sum_nonneg (fun e _ => mul_nonneg (hp a e) (sq_nonneg _))
  have he : (∑ e,p a e*(D a e-F a)^2) =
      (∑ e,p a e*(D a e)^2)-pA a*(F a)^2 := by
    calc
      _ = ∑ e,(p a e*(D a e)^2 - (2*F a)*(p a e*D a e)+p a e*(F a)^2) := by
        apply Finset.sum_congr rfl
        intro e _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
          ← Finset.sum_mul,hmean,hmass]
        ring
  rw [he] at h0
  exact sub_nonneg.mp h0

omit [Fintype A] in
/-- Reset kills the expectation of the context correction term.
The A,Z factorization is a true joint-law identity from the five-point
path, not a pairwise proxy for the joint reset C ⟂ (B,Z). -/
theorem centered_endpoint_tower (p : A → C → Z → ℝ)
    (pA : A → ℝ) (pZ β : Z → ℝ) (F : A → ℝ) (Fctx : A → C → Z → ℝ)
    (hAZ : ∀ a z, ∑ c,p a c z=pA a*pZ z)
    (hbalanced : ∑ z,pZ z*β z=0)
    (htower : ∀ a, ∑ c,∑ z, p a c z*Fctx a c z=pA a*F a) :
    ∀ a, (∑ c,∑ z, p a c z*(Fctx a c z-β z))=pA a*F a := by
  intro a
  have hβ : (∑ c,∑ z,p a c z*β z)=0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,hAZ]
    simp only [mul_assoc,← Finset.mul_sum,hbalanced,mul_zero]
  simp only [mul_sub,Finset.sum_sub_distrib,htower,hβ,sub_zero]

/-- Exactly E W >= E F^2 after writing W as centered squared posterior
bias in the actual joint table. Actual path supplies hAZ and probability
marginals; sign sums supply hbalanced and htower. -/
theorem endpoint_variance_bound (p : A → C → Z → ℝ)
    (pA : A → ℝ) (pZ β : Z → ℝ) (F : A → ℝ) (Fctx : A → C → Z → ℝ)
    (hp : ∀ a c z,0≤p a c z)
    (hmass : ∀ a, ∑ c,∑ z,p a c z=pA a)
    (hAZ : ∀ a z, ∑ c,p a c z=pA a*pZ z)
    (hbalanced : ∑ z,pZ z*β z=0)
    (htower : ∀ a, ∑ c,∑ z,p a c z*Fctx a c z=pA a*F a) :
    (∑ a,pA a*(F a)^2) ≤ ∑ a,∑ c,∑ z,p a c z*(Fctx a c z-β z)^2 := by
  have hD := centered_endpoint_tower p pA pZ β F Fctx hAZ hbalanced htower
  have hJ := conditional_square
    (fun a (e : C × Z) => p a e.1 e.2)
    (fun a (e : C × Z) => Fctx a e.1 e.2-β e.2) pA F
    (fun a ⟨c,z⟩ => hp a c z)
    (fun a => by simpa only [Fintype.sum_prod_type] using hmass a)
    (fun a => by simpa only [Fintype.sum_prod_type] using hD a)
  simpa only [Fintype.sum_prod_type] using hJ

#print axioms ForgettingClassicalEndpointJensen.conditional_square
#print axioms ForgettingClassicalEndpointJensen.centered_endpoint_tower
#print axioms ForgettingClassicalEndpointJensen.endpoint_variance_bound
end
end ForgettingClassicalEndpointJensen
