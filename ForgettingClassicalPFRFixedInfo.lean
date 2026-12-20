module

public import ForgettingClassicalPFRLatentMarginal

/-! Literal equality of the fixed finite-table objective and genuine PFR
mutual information. Uses exact measured singleton probabilities. -/
@[expose] public section

namespace ForgettingClassicalPFRFixedInfo
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
open ForgettingClassicalPFRLatentMarginal (actual_rowMass real_mass_cond unconditional_set_split)
open ForgettingClassicalPFRPosteriorGrouping (cell)
open ForgettingClassicalPFRPosteriorVariance (rowMass rowKernel rowKernel_exact)
open ForgettingClassicalFixedChannel (tableEntropy outMass fixedInfo)
noncomputable section

variable {Ω U M : Type*} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace M]
  [MeasurableSingletonClass U] [MeasurableSingletonClass M] [Fintype U] [Fintype M]

theorem entropy_eq_finite_atoms (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ]
    (A : Ω → U) (hA : Measurable A) :
    entropy A μ=tableEntropy (fun u => μ.real (A ⁻¹' {u})) := by
  rw [entropy_eq_sum,tsum_fintype]
  unfold tableEntropy
  exact Finset.sum_congr rfl (fun u _ => congrArg Real.negMulLog
    (map_measureReal_apply hA (.singleton u)))

/-- The normalized actual table row agrees pointwise with the genuine
conditional distribution whenever that row has positive mass. Null rows
are arbitrary as permitted by the objective, not assigned fake conditionals. -/
theorem actual_kernel_eq_cond [DecidableEq U]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : Ω → U) (B : Ω → M)
    (hA : Measurable A) (hB : Measurable B) (u₀ u : U) (m : M)
    (hm : μ.real (B ⁻¹' {m})≠0) :
    rowKernel (fun m u => μ.real (cell A B u m)) u₀ m u =
      (μ[|B ⁻¹' {m}]).real (A ⁻¹' {u}) := by
  let w := fun m u => μ.real (cell A B u m)
  have hw : ∀ m u,0≤w m u := fun _ _ => measureReal_nonneg
  have hf := (rowKernel_exact w hw u₀).2.2 m u
  change rowKernel w u₀ m u = _
  have hp : rowMass w m = μ.real (B ⁻¹' {m}) := actual_rowMass μ A B hA hB m
  rw [hp] at hf
  apply mul_left_cancel₀ hm
  rw [hf,real_mass_cond μ (hB (.singleton m))]; rfl

theorem actual_outMass_eq_atom [DecidableEq U] [DecidableEq M]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : Ω → U) (B : Ω → M)
    (hB : Measurable B) (hA : Measurable A) (u₀ u : U) :
    let w := fun m u => μ.real (cell A B u m)
    outMass (rowKernel w u₀) (rowMass w) u = μ.real (A ⁻¹' {u}) := by
  let w := fun m u => μ.real (cell A B u m)
  have hw : ∀ m u,0≤w m u := fun _ _ => measureReal_nonneg
  have hfact : ∀ m v,rowMass w m*rowKernel w u₀ m v=w m v :=
    (rowKernel_exact w hw u₀).2.2
  change outMass (rowKernel w u₀) (rowMass w) u = _
  unfold outMass
  simp only [hfact]
  exact unconditional_set_split μ B hB (A ⁻¹' {u}) (hA (.singleton u))

/-- This discharges the entropy-to-table semantic premise, without any
stochastic screening assumption. The table is built from the original,
possibly duplicate-bias M labels. -/
theorem fixedInfo_eq_mutualInfo [DecidableEq U] [DecidableEq M]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → U) (B : Ω → M)
    (hA : Measurable A) (hB : Measurable B) (u₀ : U) :
    let w := fun m u => μ.real (cell A B u m)
    fixedInfo (rowKernel w u₀) (rowMass w) = mutualInfo B A μ := by
  let w := fun m u => μ.real (cell A B u m)
  let K := rowKernel w u₀
  let p := rowMass w
  have hp (m : M) : p m=μ.real (B ⁻¹' {m}) := actual_rowMass μ A B hA hB m
  have hOut : outMass K p = fun u => μ.real (A ⁻¹' {u}) :=
    funext (actual_outMass_eq_atom μ A B hB hA u₀)
  have hc : (∑ m,p m*tableEntropy (K m)) = condEntropy A B μ := by
    rw [condEntropy_eq_sum_fintype A B μ hB]
    apply Finset.sum_congr rfl
    intro m _
    rw [hp m]
    by_cases hz : μ.real (B ⁻¹' {m})=0
    · simp [hz]
    · have H := ENNReal.toReal_ne_zero.mp hz
      have : IsProbabilityMeasure (μ[|B ⁻¹' {m}]) :=
        cond_isProbabilityMeasure_of_finite H.1 H.2
      have hK : K m = fun u => (μ[|B ⁻¹' {m}]).real (A ⁻¹' {u}) :=
        funext (fun u => actual_kernel_eq_cond μ A B hA hB u₀ u m hz)
      rw [hK,← entropy_eq_finite_atoms _ A hA]
  change fixedInfo K p = mutualInfo B A μ
  unfold fixedInfo
  rw [hOut,hc,← entropy_eq_finite_atoms μ A hA,
    mutualInfo_eq_entropy_sub_condEntropy' hB hA μ]

#print axioms ForgettingClassicalPFRFixedInfo.actual_kernel_eq_cond
#print axioms ForgettingClassicalPFRFixedInfo.fixedInfo_eq_mutualInfo
end
end ForgettingClassicalPFRFixedInfo
