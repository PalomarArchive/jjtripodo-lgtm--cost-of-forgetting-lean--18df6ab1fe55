module

public import CostOfForgettingDefs

public import ForgettingClassicalPFRFixedInfo

/-! Literal ±1 coding, admissibility, and objective identification for the
finite table. This does not prove the binary analytic lower bound. -/
@[expose] public section

namespace ForgettingClassicalPFRFixedObjective
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
open ForgettingClassicalPFRBinaryEntropy (bias mutualInfo_bool)
open ForgettingClassicalPFRPosteriorGrouping (cell)
open ForgettingClassicalPFRPosteriorVariance (rowMass rowKernel fixedVariance_eq_actual)
open ForgettingClassicalPFRLatentMarginal (actual_rowMass actual_latent_mean actual_latent_mass_one)
open ForgettingClassicalPFRFixedInfo (fixedInfo_eq_mutualInfo)
open ForgettingClassicalFixedChannel (localObjective)
open ForgettingClassicalBinaryTent (f)
noncomputable section


theorem signCode_range (b : Bool) : signCode b ∈ Icc (-1:ℝ) 1 := by
  cases b <;> norm_num [signCode]

variable {Ω U M : Type*} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace M]
  [MeasurableSingletonClass U] [MeasurableSingletonClass M] [Fintype U] [Fintype M]

theorem bias_eq_signed_mass_sum (μ : Measure Ω) (Y : Ω → Bool)
    (hY : Measurable Y) :
    bias Y μ = ∑ b,μ.real (Y ⁻¹' {b})*signCode b := by
  simp only [bias,map_measureReal_apply hY (.singleton true),
    map_measureReal_apply hY (.singleton false),Fintype.sum_bool]
  norm_num [signCode]; ring

theorem bias_range (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ] (Y : Ω → Bool) :
    bias Y μ ∈ Icc (-1:ℝ) 1 := by
  rcases eq_zero_or_isProbabilityMeasure (μ := μ) with rfl | hp
  · simp [bias,Measure.real]
  · let _ := hp
    let ν := μ.map Y
    have : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
    have h1 (b : Bool) : ν.real {b} ≤ 1 := by
      have hh : ν.real {b} ≤ ν.real Set.univ :=
        measureReal_mono (Set.subset_univ ({b} : Set Bool))
      have hu : ν.real Set.univ = 1 := by rw [Measure.real, measure_univ, ENNReal.toReal_one]
      exact hh.trans_eq hu
    have hn (b : Bool) : 0≤ν.real {b} := measureReal_nonneg
    change -1≤ν.real {true}-ν.real {false} ∧ ν.real {true}-ν.real {false}≤1
    exact ⟨by linarith [hn true,h1 false],by linarith [h1 true,hn false]⟩

theorem actual_latent_feasible [DecidableEq M]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → U) (B : Ω → M) (Y : Ω → Bool)
    (hA : Measurable A) (hB : Measurable B) (hY : Measurable Y) :
    let w := fun m u => μ.real (cell A B u m)
    let h := fun m => bias Y (μ[|B ⁻¹' {m}])
    (rowMass w ∈ ForgettingClassicalTwoSupport.fibre h (bias Y μ)) ∧
      (∀ m,h m ∈ Icc (-1:ℝ) 1) := by
  dsimp only
  refine ⟨⟨?_,actual_latent_mass_one μ A B hA hB,
    actual_latent_mean μ A B Y hA hB hY⟩,?_⟩
  · intro m
    rw [actual_rowMass μ A B hA hB]
    exact measureReal_nonneg
  · intro m
    exact bias_range (μ[|B ⁻¹' {m}]) Y

/-- The value at the actual table is exactly the genuine, paid local
two-hop objective before analytic reduction. The center and all row
scores are measured, not stipulated. -/
theorem actual_localObjective_eq [DecidableEq U] [DecidableEq M]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → U) (B : Ω → M) (Y : Ω → Bool)
    (hA : Measurable A) (hB : Measurable B) (hY : Measurable Y)
    (hs : CondIndepFun A Y B μ) (u₀ : U) (cost : ℝ → ℝ) :
    let w := fun m u => μ.real (cell A B u m)
    let h := fun m => bias Y (μ[|B ⁻¹' {m}])
    let W := (∑ u,μ.real (A ⁻¹' {u})*(bias Y (μ[|A ⁻¹' {u}]))^2)-(bias Y μ)^2
    localObjective (rowKernel w u₀) h (bias Y μ) f cost (rowMass w) =
      mutualInfo A B μ+mutualInfo B Y μ-2*cost W := by
  dsimp only
  unfold localObjective
  rw [fixedInfo_eq_mutualInfo μ A B hA hB u₀,
    fixedVariance_eq_actual μ A B Y hA hB hY hs u₀,
    mutualInfo_comm hB hA μ,mutualInfo_bool B Y hB hY μ]
  simp only [actual_rowMass μ A B hA hB]
  ring

#print axioms ForgettingClassicalPFRFixedObjective.signCode_range
#print axioms ForgettingClassicalPFRFixedObjective.bias_eq_signed_mass_sum
#print axioms ForgettingClassicalPFRFixedObjective.bias_range
#print axioms ForgettingClassicalPFRFixedObjective.actual_latent_feasible
#print axioms ForgettingClassicalPFRFixedObjective.actual_localObjective_eq
end
end ForgettingClassicalPFRFixedObjective
