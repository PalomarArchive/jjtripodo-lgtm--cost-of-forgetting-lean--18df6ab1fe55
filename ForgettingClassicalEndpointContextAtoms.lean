module

public import ForgettingClassicalConditionalContext
public import ForgettingClassicalPFRFixedObjective

/-! Exact atomic event identification for the endpoint context (C,Z).
This is the measure/coordinate bridge, before centered variance algebra. -/
@[expose] public section

namespace ForgettingClassicalEndpointContextAtoms
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
open ForgettingClassicalFinitePath ForgettingClassicalAtomMeasure
  ForgettingClassicalConditionalContext
open ForgettingClassicalPFRFixedObjective (signCode)
noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S]
variable (π : S → ℝ) (P Q R : ForgettingClassicalFinitePath.K (S := S))
variable (hπ : ∀ s,0≤π s) (hP : ∀ s t,0≤P s t)
  (hQ : ∀ s t,0≤Q s t) (hR : ∀ s t,0≤R s t)
include hπ hP hQ hR

/-- Read a literal A,C,Z event with an arbitrary B mask by a finite sum
over the original X,B coordinates. -/
theorem original_acz_mask (a c z : S) (T : Finset S) :
    (pathMeasure π P Q R).real
      ((context ⁻¹' {(c,z)} ∩ A ⁻¹' {a}) ∩ B ⁻¹' (↑T : Set S)) =
        ∑ x,∑ b ∈ T,path π P Q R c a x b z := by
  classical
  let E : Set (PathSpace S) :=
    (context ⁻¹' {(c,z)} ∩ A ⁻¹' {a}) ∩ B ⁻¹' (↑T : Set S)
  have hE : MeasurableSet E := .of_discrete
  have hF : Finset.univ.filter (fun s : PathSpace S => s∈E) =
      ({c} : Finset S) ×ˢ (({a} : Finset S) ×ˢ
        ((Finset.univ : Finset S) ×ˢ (T ×ˢ ({z} : Finset S)))) := by
    ext s
    rcases s with ⟨c',a',x',b',z'⟩
    simp [E,context,C,A,B,Z,Finset.mem_product,and_assoc,and_comm,and_left_comm,eq_comm]
  change (pathMeasure π P Q R).real E = _
  rw [Measure.real,pathMeasure_apply π P Q R E hE]
  let Bx := ({c} : Finset S) ×ˢ (({a} : Finset S) ×ˢ
        ((Finset.univ : Finset S) ×ˢ (T ×ˢ ({z} : Finset S))))
  trans (∑ s ∈ Bx, pathWeight π P Q R s).toReal
  · congr 1
    apply Finset.sum_congr
    · ext s
      change _ ↔ s ∈ Bx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [Bx]
      rw [← hF]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    · intro s _
      rfl
  dsimp only [Bx]
  simp only [Finset.sum_product,Finset.sum_singleton,pathWeight,A,B,C,M,Z]
  have hInner (x : S) :
      (∑ b ∈ T,ENNReal.ofReal (path π P Q R c a x b z)) =
        ENNReal.ofReal (∑ b ∈ T,path π P Q R c a x b z) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    exact fun b _ => path_nonneg hπ hP hQ hR c a x b z
  simp_rw [hInner]
  have hn (x : S) : 0 ≤ ∑ b ∈ T, path π P Q R c a x b z :=
    Finset.sum_nonneg (fun b _ => path_nonneg hπ hP hQ hR c a x b z)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hn x),
    ENNReal.toReal_ofReal (Finset.sum_nonneg (fun x _ => hn x))]

#print axioms ForgettingClassicalEndpointContextAtoms.original_acz_mask

theorem original_acz_signed (a c z : S) (readout : S → Bool) :
    let D := context ⁻¹' {(c,z)} ∩ A ⁻¹' {a}
    let Y := readout ∘ B
    (pathMeasure π P Q R).real (D ∩ Y ⁻¹' {true}) -
      (pathMeasure π P Q R).real (D ∩ Y ⁻¹' {false}) =
        ForgettingClassicalActualEndpoint.aczY π P Q R (signCode ∘ readout) a c z := by
  classical
  dsimp only
  have hmask (b : Bool) : (readout ∘ B) ⁻¹' {b} =
      B ⁻¹' (↑(Finset.univ.filter (fun s : S => readout s=b)) : Set S) := by
    ext x
    simp
  rw [hmask true,hmask false,original_acz_mask π P Q R hπ hP hQ hR,
    original_acz_mask π P Q R hπ hP hQ hR]
  unfold ForgettingClassicalActualEndpoint.aczY
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  cases hb : readout b <;> simp [signCode,hb,Function.comp_apply]

/-- Exact A-preimage mass in the actual positive C,Z conditional law. -/
theorem context_A_mass
    (hrow : rowOne P) (hreset : Q*R*P=reset π) (a c z : S) :
    (contextLaw π P Q R (c,z)).real (A ⁻¹' {a}) =
      ForgettingClassicalActualEndpoint.acz π P Q R a c z/(π c*π z) := by
  let E := context ⁻¹' {(c,z)}
  let μ := pathMeasure π P Q R
  have hE : MeasurableSet E := .of_discrete
  have H := original_acz_mask π P Q R hπ hP hQ hR a c z Finset.univ
  have Ha : μ.real (E ∩ A ⁻¹' {a}) =
      ForgettingClassicalActualEndpoint.acz π P Q R a c z := by
    simpa [μ,E,ForgettingClassicalActualEndpoint.acz] using H
  change (μ[|E]).real (A ⁻¹' {a}) = _
  simp only [Measure.real,ProbabilityTheory.cond_apply hE,ENNReal.toReal_mul,ENNReal.toReal_inv]
  change (μ.real E)⁻¹ * μ.real (E ∩ A ⁻¹' {a}) = _
  rw [Ha,show μ.real E=π c*π z from actual_context_mass π P Q R hπ hP hQ hR hrow hreset (c,z)]
  ring

/-- The conditional posterior is exactly the previously used aczY/acz,
including null A cells. No reset identity is needed for this local ratio. -/
theorem context_A_posterior (a c z : S) (readout : S → Bool) :
    ForgettingClassicalPFRBinaryEntropy.bias (readout ∘ B)
        ((contextLaw π P Q R (c,z))[|A ⁻¹' {a}]) =
      ForgettingClassicalActualContext.post π P Q R (signCode ∘ readout) a c z := by
  let μ := pathMeasure π P Q R
  let E := context ⁻¹' {(c,z)}
  let Y := readout ∘ B
  have hY : Measurable Y := .of_discrete
  have : IsFiniteMeasure μ := by
    constructor
    change pathMeasure π P Q R Set.univ < ∞
    rw [pathMeasure_apply π P Q R Set.univ MeasurableSet.univ]
    exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)
  change ForgettingClassicalPFRBinaryEntropy.bias Y ((μ[|E])[|A ⁻¹' {a}]) = _
  rw [ProbabilityTheory.cond_cond_eq_cond_inter (.of_discrete : MeasurableSet E)
    (.of_discrete : MeasurableSet (A ⁻¹' {a})) μ]
  let D := E ∩ A ⁻¹' {a}
  have hD : MeasurableSet D := .of_discrete
  change ForgettingClassicalPFRBinaryEntropy.bias Y (μ[|D]) = _
  have H := original_acz_mask π P Q R hπ hP hQ hR a c z Finset.univ
  have Ha : μ.real D = ForgettingClassicalActualEndpoint.acz π P Q R a c z := by
    simpa [μ,D,E,ForgettingClassicalActualEndpoint.acz] using H
  have Hy := original_acz_signed π P Q R hπ hP hQ hR a c z readout
  change μ.real (D ∩ Y ⁻¹' {true})-μ.real (D ∩ Y ⁻¹' {false}) =
    ForgettingClassicalActualEndpoint.aczY π P Q R (signCode ∘ readout) a c z at Hy
  unfold ForgettingClassicalPFRBinaryEntropy.bias
  rw [map_measureReal_apply hY (.singleton true),map_measureReal_apply hY (.singleton false)]
  simp only [Measure.real,ProbabilityTheory.cond_apply hD,ENNReal.toReal_mul,
    ENNReal.toReal_inv,← mul_sub]
  change (μ.real D)⁻¹*(μ.real (D ∩ Y ⁻¹' {true})-μ.real (D ∩ Y ⁻¹' {false})) = _
  rw [Ha,Hy]
  unfold ForgettingClassicalActualContext.post ForgettingClassicalActualEndpoint.bias
  ring

#print axioms ForgettingClassicalEndpointContextAtoms.original_acz_signed
#print axioms ForgettingClassicalEndpointContextAtoms.context_A_mass
#print axioms ForgettingClassicalEndpointContextAtoms.context_A_posterior
end
end ForgettingClassicalEndpointContextAtoms
