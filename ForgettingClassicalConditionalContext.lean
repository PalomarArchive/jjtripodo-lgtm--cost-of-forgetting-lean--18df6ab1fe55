module

public import ForgettingClassicalStationaryInfo
public import ForgettingClassicalActualContext

@[expose] public section

namespace ForgettingClassicalConditionalContext
open Matrix MeasureTheory ProbabilityTheory Filter Set
open ForgettingClassicalFinitePath ForgettingClassicalAtomMeasure
  ForgettingClassicalStationaryInfo ForgettingClassicalActualScreens
open scoped ENNReal BigOperators ProbabilityTheory
noncomputable section

/-- Restrict the actual joint screening at (M,C) to any fixed context C.
This applies to a conditioned law even when the original C-context is
null; in that case there are no nonzero M atoms to check. -/
theorem restrict_context_screening {Ω F G K J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace G]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Countable K]
    [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → F} {Y : Ω → G} {M : Ω → K} {C : Ω → J}
    (hM : Measurable M) (hC : Measurable C)
    (h : CondIndepFun X Y (fun ω => (M ω,C ω)) μ) (c : J) :
    CondIndepFun X Y M (μ[|C ⁻¹' {c}]) := by
  rw [condIndepFun_iff,ae_iff_of_countable] at h ⊢
  intro m hm
  let D := C ⁻¹' {c}
  let E := M ⁻¹' {m}
  have hD : MeasurableSet D := hC (.singleton c)
  have hE : MeasurableSet E := hM (.singleton m)
  have hset : (fun ω => (M ω,C ω)) ⁻¹' {(m,c)} = D ∩ E := by
    ext ω
    simp [D,E,and_comm]
  have hDE : μ (D ∩ E) ≠ 0 := by
    rw [Measure.map_apply hM (.singleton m),ProbabilityTheory.cond_apply hD] at hm
    intro hzero
    exact hm (by simp [D,E,hzero])
  have hNZ : (μ.map (fun ω => (M ω,C ω))) {(m,c)}≠0 := by
    rw [Measure.map_apply (hM.prodMk hC) (.singleton (m,c)),hset]
    exact hDE
  change IndepFun X Y ((μ[|D])[|E])
  rw [ProbabilityTheory.cond_cond_eq_cond_inter hD hE μ,← hset]
  exact h (m,c) hNZ

theorem restricted_readout_screening {Ω F G H K J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace G] [MeasurableSpace H]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Countable K]
    [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → F} {Y : Ω → G} {M : Ω → K} {C : Ω → J} {f : G → H}
    (hf : Measurable f) (hM : Measurable M) (hC : Measurable C)
    (h : CondIndepFun X Y (fun ω => (M ω,C ω)) μ) (c : J) :
    CondIndepFun X (f ∘ Y) M (μ[|C ⁻¹' {c}]) := by
  have hs := restrict_context_screening hM hC h c
  rw [condIndepFun_iff] at hs ⊢
  filter_upwards [hs] with i hi
  simpa only [Function.id_comp] using hi.comp measurable_id hf

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S]
variable {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]

def context (s : PathSpace S) : S × S := (C s,Z s)

def contextLaw (π : S → ℝ) (P Q R : ForgettingClassicalFinitePath.K (S := S))
    (e : S × S) : Measure (PathSpace S) := (pathMeasure π P Q R)[|context ⁻¹' {e}]

theorem actual_context_mass (π : S → ℝ) (P Q R : ForgettingClassicalFinitePath.K (S := S))
    (hπ₀ : ∀ s,0≤π s) (hP₀ : ∀ s t,0≤P s t)
    (hQ₀ : ∀ s t,0≤Q s t) (hR₀ : ∀ s t,0≤R s t)
    (hP : rowOne P) (hQR : Q*R*P=reset π) (e : S × S) :
    (pathMeasure π P Q R).real (context ⁻¹' {e}) = π e.1*π e.2 := by
  unfold pathMeasure Measure.real
  rw [atom_singleton_grouped _ context .of_discrete e,
    show context=(fun p => (C p,Z p)) from rfl,
    pairCZ π P Q R hπ₀ hP₀ hQ₀ hR₀ hQR hP e.1 e.2,ENNReal.toReal_ofReal]
  exact mul_nonneg (hπ₀ _) (hπ₀ _)

/-- EXACT PFR conditional-MI summands on the concrete C,Z contexts.
The real weights are the actual stationary endpoint-product weights, not
introduced by a free averaging assumption. Valid also on null contexts. -/
theorem actual_context_cmi_sum (π : S → ℝ) (P Q R : ForgettingClassicalFinitePath.K (S := S))
    (hπ₀ : ∀ s,0≤π s) (hπ : ∑ s,π s=1) (hP₀ : ∀ s t,0≤P s t)
    (hQ₀ : ∀ s t,0≤Q s t) (hR₀ : ∀ s t,0≤R s t)
    (hP : rowOne P) (hQ : rowOne Q) (hR : rowOne R)
    (hQR : Q*R*P=reset π)
    (X : PathSpace S → V) (Y : PathSpace S → W) :
    condMutualInfo X Y context (pathMeasure π P Q R) =
      ∑ e, (π e.1*π e.2)*mutualInfo X Y (contextLaw π P Q R e) := by
  let _ := pathMeasure_prob π P Q R hπ₀ hP₀ hQ₀ hR₀ hπ hP hQ hR
  rw [condMutualInfo_eq_sum' (.of_discrete : Measurable (@context S))]
  apply Finset.sum_congr rfl
  intro e _
  rw [actual_context_mass π P Q R hπ₀ hP₀ hQ₀ hR₀ hP hQR]
  rfl

theorem actual_context_stochastic_local_screen
    (π : S → ℝ) (P : ForgettingClassicalFinitePath.K (S := S)) (m i : ℕ) (hi : i<m)
    (hπ₀ : ∀ s,0≤π s) (hπ : ∑ s,π s=1) (hP₀ : ∀ s t,0≤P s t)
    (hP : rowOne P) (hsP : invariant π P) (hreset : P^m=reset π)
    (f : S → W) (hf : Measurable f) (e : S × S) :
    CondIndepFun A (f ∘ B) M (contextLaw π P (P^i) (P^(m-1-i)) e) := by
  have hs := actual_stationary_reset_screens π P m i hi hπ₀ hπ hP₀ hP hsP hreset
  let _ := pathMeasure_prob π P (P^i) (P^(m-1-i))
    hπ₀ hP₀ (power_nonneg hP₀ _) (power_nonneg hP₀ _) hπ hP
      (rowOne_pow hP _) (rowOne_pow hP _)
  exact restricted_readout_screening hf .of_discrete (.of_discrete : Measurable (@context S))
    hs.2.2.2.2.2.2 e

#print axioms ForgettingClassicalConditionalContext.restrict_context_screening
#print axioms ForgettingClassicalConditionalContext.actual_context_cmi_sum
#print axioms ForgettingClassicalConditionalContext.actual_context_stochastic_local_screen
end
end ForgettingClassicalConditionalContext
