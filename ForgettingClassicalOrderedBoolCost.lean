module

public import ForgettingClassicalAffineVariance
public import ForgettingClassicalLocalBinaryCost

/-! Scalar-provider join for a sorted pair of actual Boolean latent
scores. The only separate input is the transparent binary table entropy
identity; the moment, variance and curve joins are literal. -/
@[expose] public section

namespace ForgettingClassicalOrderedBoolCost
open Set
open ForgettingClassicalTwoSupport (fibre)
open ForgettingClassicalFixedChannel
open ForgettingClassicalPFRFixedObjective (signCode signCode_range)
open ForgettingClassicalAffineVariance
open ForgettingClassicalBinaryTent (f)
open ForgettingClassicalEnvelopeExplicit (L)
noncomputable section

theorem ordered_bool_objective_nonnegative
    {U : Type} [Fintype U]
    (K : Bool → U → ℝ) (h p : Bool → ℝ) (t : ℝ)
    (hK : ∀ i u,0≤K i u) (hn : ∀ i,∑ u,K i u=1)
    (hh : ∀ i,h i∈Icc (-1:ℝ) 1) (hp : p∈fibre h t)
    (hord : h false≤h true)
    (C : ℝ → ℝ) (hC : ConvexOn ℝ (Icc (0:ℝ) 1) C) (hC0 : C 0=0)
    (hminor : ∀ v∈Icc (0:ℝ) 1,C v≤L v)
    (hInfo : fixedInfo K p =
      (∑ u,outMass K p u*f (posterior (outMass K p u) (outMoment K signCode p u))) -
        f (∑ b,p b*signCode b)) :
    0≤localObjective K h t f C p := by
  let a := (h true-h false)/2
  let b := (h true+h false)/2
  let μ := ∑ i,p i*signCode i
  let d := outMass K p
  let n := outMoment K signCode p
  let r := fun u => posterior (d u) (n u)
  have ha : 0≤a := div_nonneg (sub_nonneg.mpr hord) (by norm_num)
  have hminus : b-a=h false := by dsimp [a,b]; ring
  have hplus : b+a=h true := by dsimp [a,b]; ring
  have hAff : h = fun i => b+a*signCode i := by
    funext i
    cases i <;> norm_num [signCode] <;> linarith
  have hpS : p∈fibre signCode μ := ⟨hp.1,hp.2.1,rfl⟩
  have hprob : ∑ u,d u=1 := (total_output K signCode μ hn hpS).1
  have hdn u := out_bounds K signCode μ hK signCode_range hpS u
  have hr (u : U) : r u∈Icc (-1:ℝ) 1 := by
    obtain ⟨hd,hl,hu⟩ := hdn u
    change 0≤d u at hd
    change -d u≤n u at hl
    change n u≤d u at hu
    by_cases hd0 : d u=0
    · simp [r,posterior,hd0]
    · have H := lt_of_le_of_ne hd (fun e => hd0 e.symm)
      exact ⟨(le_div_iff₀ H).mpr (by simpa using hl),
        (div_le_iff₀ H).mpr (by simpa using hu)⟩
  have hV := (fixedVariance_range K signCode μ hK hn signCode_range hpS).1
  obtain ⟨z,hz,hEq⟩ := sign_variance_coordinate d n μ
    (fun u => (hdn u).1) (fun u => (hdn u).2) hprob hV
  have hsquare (u : U) : d u*(r u)^2=perspective (d u) (n u) := by
    by_cases hz : d u=0
    · simp [r,posterior,perspective,hz]
    · unfold r posterior perspective
      field_simp [hz]
  have hμform : μ=p true-p false := by
    unfold μ
    norm_num [Fintype.sum_bool,signCode]; ring
  have hpsum : p false+p true=1 := by
    simpa [Fintype.sum_bool,add_comm] using hp.2.1
  have hμ : μ∈Icc (-1:ℝ) 1 := by
    rw [hμform]
    exact ⟨by linarith [hp.1 true],by linarith [hp.1 false]⟩
  have ht : t=b+a*μ := by
    rw [← hp.2.2,hAff]
    simp only [mul_add,Finset.sum_add_distrib,show ∀ i, p i*b=b*p i by
      intro i; ring,show ∀ i,p i*(a*signCode i)=a*(p i*signCode i) by
      intro i; ring,← Finset.mul_sum,hp.2.1,mul_one,μ]
  have hVar : fixedVariance K h t p=(1-μ^2)*(z*a^2) := by
    have H := affine_fixedVariance K p signCode μ b a hK hn signCode_range hpS
    rw [hAff,ht]
    rw [H]
    have hV' : fixedVariance K signCode μ p = (1-μ^2)*z := by
      change (∑ u,d u*(r u)^2)=μ^2+(1-μ^2)*z at hEq
      have hsum : (∑ u,d u*(r u)^2) = ∑ u,perspective (d u) (n u) :=
        Finset.sum_congr rfl (fun u _ => hsquare u)
      change (∑ u,perspective (d u) (n u))-μ^2 = _
      linarith only [hEq,hsum]
    rw [hV']
    ring
  have hJ := ForgettingClassicalBinaryCombination.local_binary_cost_from_moment d r
    (fun u => (hdn u).1) hprob hr C hC hC0 hminor ha hμ
      (by rw [hminus]; exact (hh false).1) (by rw [hplus]; exact (hh true).2) hz hEq
  have hptrue : (1+μ)/2=p true := by linarith [hμform,hpsum]
  have hpfalse : (1-μ)/2=p false := by linarith [hμform,hpsum]
  rw [hptrue,hpfalse,hminus,hplus,← ht] at hJ
  have hw : (∑ i,p i*f (h i)) = p false*f (h false)+p true*f (h true) := by
    rw [Fintype.sum_bool,add_comm]
  unfold localObjective
  rw [hInfo,hVar,hw]
  change 0 ≤ (∑ u,d u*f (r u))-f μ+
    (p false*f (h false)+p true*f (h true))-f t-2*C ((1-μ^2)*(z*a^2))
  linarith

#print axioms ForgettingClassicalOrderedBoolCost.ordered_bool_objective_nonnegative
end
end ForgettingClassicalOrderedBoolCost
