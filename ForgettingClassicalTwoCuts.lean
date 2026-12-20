module

public import PFR.ForMathlib.Entropy.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith

/-!
Source-only adapter to pinned PFR 54dc86a9c2eb28daf5b9f7593205cdc12345f27c.
Converse uses natural-log information. This file does not claim the local
two-hop entropy-envelope inequality, finite Markov screening construction,
or endpoint conditional-variance/Jensen estimate as formalized.
-/
@[expose] public section

namespace ForgettingClassicalTwoCuts
open MeasureTheory ProbabilityTheory Function
open scoped BigOperators

variable {Ω S T : Type*} [MeasurableSpace Ω]
  [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

abbrev pair {A B : Type*} (X : Ω → A) (Y : Ω → B) : Ω → A × B :=
  fun ω => (X ω,Y ω)

theorem cmi_difference {A B C : Type*}
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    [MeasurableSpace C] [MeasurableSingletonClass C] [Finite C]
    {X : Ω → A} {Y : Ω → B} {W : Ω → C}
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W) :
    condMutualInfo X Y W μ = condEntropy X W μ - condEntropy X (pair Y W) μ := by
  exact condMutualInfo_eq' hX hY hW μ

theorem swap_condition {A B C : Type*}
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    [MeasurableSpace C] [MeasurableSingletonClass C] [Finite C]
    {X : Ω → A} {Y : Ω → B} {W : Ω → C}
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W) :
    condEntropy X (pair W Y) μ = condEntropy X (pair Y W) μ := by
  exact condEntropy_of_injective' μ hX (hY.prodMk hW) Prod.swap
    Prod.swap_injective (measurable_swap.comp (hY.prodMk hW))

theorem mi_drop_of_screening {X Y Z : Ω → S}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (h : CondIndepFun X Z Y μ) :
    mutualInfo X Y μ - mutualInfo X Z μ = condMutualInfo X Y Z μ := by
  have h0 := (condMutualInfo_eq_zero hX hZ).mpr h
  rw [cmi_difference hX hZ hY] at h0
  rw [mutualInfo_eq_entropy_sub_condEntropy hX hY μ,
    mutualInfo_eq_entropy_sub_condEntropy hX hZ μ, cmi_difference hX hY hZ,
    swap_condition hX hZ hY]
  linarith

private theorem nested_condition_swap {X Y Z W : Ω → S}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (hW : Measurable W) :
    condEntropy X (pair Z (pair Y W)) μ = condEntropy X (pair Y (pair Z W)) μ := by
  let τ : S × (S × S) → S × (S × S) := fun p => (p.2.1,(p.1,p.2.2))
  have hi : Function.Injective τ := Function.Involutive.injective (fun p => by cases p; rfl)
  exact condEntropy_of_injective' μ hX (hY.prodMk (hZ.prodMk hW)) τ hi
    (hZ.prodMk (hY.prodMk hW))

/-- Exchange which of two random variables is added to conditioning;
there is no deterministic simulation of the screened variable. -/
theorem cmi_switch {X Y Z W : Ω → S}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (hW : Measurable W) :
    condMutualInfo X Y W μ - condMutualInfo X Y (pair Z W) μ =
      condMutualInfo X Z W μ - condMutualInfo X Z (pair Y W) μ := by
  rw [cmi_difference hX hY hW, cmi_difference hX hY (hZ.prodMk hW),
    cmi_difference hX hZ hW, cmi_difference hX hZ (hY.prodMk hW),
    nested_condition_swap hX hY hZ hW]
  linarith

theorem cmi_zero_of_joint_reset {X Y Z : Ω → S}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (h : IndepFun (pair X Z) Y μ) :
    condMutualInfo X Y Z μ = 0 := by
  rw [cmi_difference hX hY hZ, swap_condition hX hZ hY,
    condEntropy_prod_eq_of_indepFun hX hZ hY h,sub_self]

/-- Exact two-cut equalities on a finite probability space. The six
screening/reset hypotheses are to be supplied by the finite Markov
path-law construction, not assumed to follow from marginal equality. -/
theorem two_cut_identities {C A M B Z : Ω → S}
    (hC : Measurable C) (hA : Measurable A) (hM : Measurable M)
    (hB : Measurable B) (hZ : Measurable Z)
    (hMCA : CondIndepFun M C A μ) (hMZB : CondIndepFun M Z B μ)
    (hACZ : IndepFun (pair A C) Z μ) (hBZC : IndepFun (pair B Z) C μ)
    (hAZCM : CondIndepFun A Z (pair M C) μ)
    (hBCZM : CondIndepFun B C (pair M Z) μ) :
    (mutualInfo A M μ - mutualInfo C M μ = condMutualInfo A M (pair C Z) μ) ∧
      (mutualInfo M B μ - mutualInfo M Z μ = condMutualInfo M B (pair C Z) μ) := by
  have h₁ := mi_drop_of_screening hM hA hC hMCA
  rw [mutualInfo_comm hM hA μ, mutualInfo_comm hM hC μ,
    condMutualInfo_comm hM hA C μ] at h₁
  have h₂ := mi_drop_of_screening hM hB hZ hMZB
  have hA₀ := cmi_zero_of_joint_reset hA hZ hC hACZ
  have hB₀ := cmi_zero_of_joint_reset hB hC hZ hBZC
  have hA₁ := (condMutualInfo_eq_zero hA hZ).mpr hAZCM
  have hB₁ := (condMutualInfo_eq_zero hB hC).mpr hBCZM
  have hcrossA := cmi_switch (μ := μ) hA hM hZ hC
  have hcrossB := cmi_switch (μ := μ) hB hM hC hZ
  rw [hA₀,hA₁,sub_zero,sub_eq_zero] at hcrossA
  rw [hB₀,hB₁,sub_zero,sub_eq_zero,
    condMutualInfo_comm hB hM Z μ, condMutualInfo_comm hB hM (pair C Z) μ] at hcrossB
  have hSwap : condMutualInfo A M (pair Z C) μ = condMutualInfo A M (pair C Z) μ := by
    rw [cmi_difference hA hM (hZ.prodMk hC), cmi_difference hA hM (hC.prodMk hZ)]
    congr 1
    · exact swap_condition hA hC hZ
    · let τ : S × (S × S) → S × (S × S) := fun p => (p.1,(p.2.2,p.2.1))
      have hi : Injective τ := Function.Involutive.injective (fun p => by rcases p with ⟨_,_,_⟩; rfl)
      exact condEntropy_of_injective' μ hA (hM.prodMk (hC.prodMk hZ)) τ hi
        (hM.prodMk (hZ.prodMk hC))
  exact ⟨h₁.trans (hcrossA.trans hSwap),h₂.trans hcrossB⟩

/-- Applying a sign readout B→Y after the stochastic screening step.
This deterministic data processing does not replace the Markov laws. -/
theorem readout_le [MeasurableSpace T] [MeasurableSingletonClass T] [Finite T]
    {M B C Z : Ω → S} (hM : Measurable M) (hB : Measurable B)
    (hC : Measurable C) (hZ : Measurable Z) (f : S → T) (hf : Measurable f) :
    condMutualInfo M (f ∘ B) (pair C Z) μ ≤ condMutualInfo M B (pair C Z) μ := by
  simpa only [Function.id_comp] using
    condMutual_comp_comp_le μ hM hB (hC.prodMk hZ) id f hf

theorem sum_information_drops (q : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range m, (q i-q (i+1)))=q 0-q m := by
  induction m with
  | zero => simp
  | succ m hm =>
    rw [Finset.sum_range_succ,hm]
    ring

/-- Global reflection/telescoping is separate from proving each paired cut
has cost ≥2*C(v). No subadditivity, asymptotic argument or optimizer. -/
theorem global_two_cut_telescope (q : ℕ → ℝ) (m : ℕ) (cost : ℝ)
    (h : ∀ i < m, 2*cost ≤ (q i-q (i+1))+(q (m-1-i)-q (m-i))) :
    (m : ℝ)*cost ≤ q 0-q m := by
  let δ : ℕ → ℝ := fun i => q i-q (i+1)
  have ht (i : ℕ) (hi : i<m) : 2*cost ≤ δ i+δ (m-1-i) := by
    dsimp [δ]
    have E : m-1-i+1=m-i := by omega
    rw [E]
    exact h i hi
  have H := Finset.sum_le_sum (fun i hi => ht i (Finset.mem_range.mp hi))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_add_distrib,
    Finset.sum_range_reflect] at H
  simp only [δ,sum_information_drops] at H
  linarith

omit [IsProbabilityMeasure μ] in
theorem entropy_endpoint_self {X : Ω → S} (hX : Measurable X) :
    mutualInfo X X μ = entropy X μ := by
  have hD := entropy_comp_of_injective μ hX (fun x => (x,x))
    (fun x y hxy => congrArg Prod.fst hxy)
  change entropy (pair X X) μ = entropy X μ at hD
  rw [mutualInfo_def,hD]
  linarith

theorem entropy_endpoint_full_reset {X Z : Ω → S}
    (hX : Measurable X) (hZ : Measurable Z) (h : IndepFun X Z μ) :
    mutualInfo X Z μ = 0 := (mutualInfo_eq_zero hX hZ).mpr h

/-- Combine stationary index equalities (already encoded in the two
given drops), local context cost after Jensen, and the reset endpoints.
This statement deliberately does not promote the local cost hypothesis
to a proof of the entropy-envelope inequality. -/
theorem entropy_of_stationary_paid_cuts {X Z : Ω → S}
    (hX : Measurable X) (hZ : Measurable Z) (hreset : IndepFun X Z μ)
    (q : ℕ → ℝ) (m : ℕ) (cost : ℝ)
    (h0 : q 0=mutualInfo X X μ) (hm : q m=mutualInfo X Z μ)
    (cut₁ cut₂ : ℕ → ℝ)
    (hl : ∀ i < m, q i-q (i+1)=cut₁ i)
    (hr : ∀ i < m, q (m-1-i)-q (m-i)=cut₂ i)
    (hpaid : ∀ i < m, 2*cost ≤ cut₁ i+cut₂ i) :
    (m : ℝ)*cost ≤ entropy X μ := by
  have ht := global_two_cut_telescope q m cost (fun i hi => by
    rw [hl i hi,hr i hi]
    exact hpaid i hi)
  rwa [h0,hm,entropy_endpoint_self hX,entropy_endpoint_full_reset hX hZ hreset,sub_zero] at ht

#print axioms ForgettingClassicalTwoCuts.entropy_of_stationary_paid_cuts
#print axioms ForgettingClassicalTwoCuts.cmi_switch
#print axioms ForgettingClassicalTwoCuts.two_cut_identities
#print axioms ForgettingClassicalTwoCuts.readout_le
#print axioms ForgettingClassicalTwoCuts.global_two_cut_telescope
end ForgettingClassicalTwoCuts
