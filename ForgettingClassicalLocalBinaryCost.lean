module

public import ForgettingClassicalSquaredBias
public import ForgettingClassicalBinaryFirst

/-! Source-only local two-atom inequality for the actual binary entropy
profile. The identity for the second moment of the conditional biases is
supplied by the separate conditional-law/variance layer. -/
@[expose] public section

namespace ForgettingClassicalBinaryCombination
open Set ForgettingClassicalBinaryTent ForgettingClassicalEnvelopeExplicit
open ForgettingClassicalBinaryFirst
noncomputable section

theorem local_binary_cost_from_moment
    {U : Type} [Fintype U] (p q : U → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hprob : ∑ i, p i = 1)
    (hq : ∀ i, q i ∈ Icc (-1:ℝ) 1)
    (C : ℝ → ℝ) (hC : ConvexOn ℝ (Icc (0:ℝ) 1) C) (hzero : C 0=0)
    (hminor : ∀ v ∈ Icc (0:ℝ) 1, C v ≤ L v)
    {a b μ z : ℝ} (ha : 0 ≤ a) (hμ : μ ∈ Icc (-1:ℝ) 1)
    (hlo : -1 ≤ b-a) (hhi : b+a ≤ 1) (hz : z ∈ Icc (0:ℝ) 1)
    (hmean : ∑ i, p i*(q i)^2 = μ^2+(1-μ^2)*z) :
    2*C ((1-μ^2)*(z*a^2)) ≤
      ((∑ i, p i*f (q i))-f μ) +
        ((1+μ)/2*f (b+a)+(1-μ)/2*f (b-a)-f (b+a*μ)) := by
  have squnit (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : t^2 ∈ Icc (0:ℝ) 1 := by
    have hplus : 0 ≤ 1+t := by linarith [ht.1]
    exact ⟨sq_nonneg _, by nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) hplus]⟩
  have hes (t : ℝ) : sqProfile (t^2) = f t := by
    unfold sqProfile
    rw [Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h,f_neg]
  have hμ2 := squnit μ hμ
  have hl : 1-μ^2 ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hμ2.2,by linarith [hμ2.1]⟩
  have ha2 : a^2 ∈ Icc (0:ℝ) 1 := squnit a ⟨by linarith,by linarith⟩
  have h0 : sqProfile 0=0 := by simp [sqProfile,f_zero]
  have hfirst := first_cost_from_squared_bias sqProfile sqProfile_convexOn h0 p
    (fun i => (q i)^2) hp hprob (fun i => squnit (q i) (hq i)) hμ2 hz hmean
  simp_rw [hes] at hfirst
  have hsecond := binary_tent_closed a b μ ha hμ hlo hhi
  have hsecond' : (1-μ^2)*sqProfile (a^2) ≤
      (1+μ)/2*f (b+a)+(1-μ)/2*f (b-a)-f (b+a*μ) := by
    simpa only [hes] using hsecond
  exact combined_binary_cost_exact_profile C hC hzero hminor hl hz ha2 hfirst hsecond'

#print axioms local_binary_cost_from_moment
end
end ForgettingClassicalBinaryCombination
