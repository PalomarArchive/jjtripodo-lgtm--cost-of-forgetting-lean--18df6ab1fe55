module

public import ForgettingClassicalPFRBinaryEntropy

/-! The literal cell posterior implied by stochastic screening, with no
positivity assumption on the parent row or its subcell. Source-only. -/
@[expose] public section

namespace ForgettingClassicalPFRPosteriorCell
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory
noncomputable section

private theorem mass_mul_cond {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {D E : Set Ω}
    (hD : MeasurableSet D) :
    μ D * (μ[|D]) E = μ (D ∩ E) := by
  by_cases hzero : μ D=0
  · have hsub : μ (D ∩ E)=0 :=
      le_antisymm ((measure_mono inter_subset_left).trans hzero.le) bot_le
    simp [hzero,hsub]
  · have H : (μ D)⁻¹ * μ D=1 :=
      ENNReal.inv_mul_cancel hzero (measure_ne_top μ D)
    have H' : μ D * (μ D)⁻¹=1 := by simpa only [mul_comm] using H
    rw [ProbabilityTheory.cond_apply hD,← mul_assoc,H',one_mul]

theorem screened_cell_mass {Ω U M Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace M] [MeasurableSpace Y]
    [MeasurableSingletonClass U] [MeasurableSingletonClass M] [MeasurableSingletonClass Y]
    [Countable M] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Ω → U) (B : Ω → M) (C : Ω → Y)
    (hB : Measurable B) (h : CondIndepFun A C B μ)
    (u : U) (m : M) (y : Y) :
    μ ((B ⁻¹' {m} ∩ A ⁻¹' {u}) ∩ C ⁻¹' {y}) =
      μ (B ⁻¹' {m} ∩ A ⁻¹' {u}) * (μ[|B ⁻¹' {m}]) (C ⁻¹' {y}) := by
  let D := B ⁻¹' {m}
  let E := A ⁻¹' {u}
  let F := C ⁻¹' {y}
  have hD : MeasurableSet D := hB (.singleton m)
  change μ ((D ∩ E) ∩ F) = μ (D ∩ E)*(μ[|D]) F
  by_cases hz : μ D=0
  · have hDE : μ (D ∩ E)=0 :=
      le_antisymm ((measure_mono inter_subset_left).trans hz.le) bot_le
    have hDEF : μ ((D ∩ E) ∩ F)=0 :=
      le_antisymm ((measure_mono inter_subset_left).trans hDE.le) bot_le
    simp [hDE,hDEF]
  · rw [condIndepFun_iff,ae_iff_of_countable] at h
    have hn : (μ.map B) {m}≠0 := by
      rwa [Measure.map_apply hB (.singleton m)]
    have hr : (μ[|D]) (E ∩ F) = (μ[|D]) E*(μ[|D]) F :=
      (indepFun_iff_measure_inter_preimage_eq_mul.mp (h m hn))
        {u} {y} (.singleton u) (.singleton y)
    rw [Set.inter_assoc,← mass_mul_cond μ hD (E := E ∩ F),hr,← mul_assoc,
      mass_mul_cond μ hD (E := E)]

/-- Each literal cell's signed joint mass equals its own mass multiplied
by the M-row binary bias, even on zero-probability cells. This is the
multiplication identity needed before summing over M or grouping equal h. -/
theorem screened_cell_bias {Ω U M : Type*}
    [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace M]
    [MeasurableSingletonClass U] [MeasurableSingletonClass M] [Countable M]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Ω → U) (B : Ω → M) (Y : Ω → Bool)
    (hB : Measurable B) (hY : Measurable Y)
    (h : CondIndepFun A Y B μ) (u : U) (m : M) :
    let E := B ⁻¹' {m} ∩ A ⁻¹' {u}
    μ.real (E ∩ Y ⁻¹' {true}) - μ.real (E ∩ Y ⁻¹' {false}) =
      μ.real E * ForgettingClassicalPFRBinaryEntropy.bias Y (μ[|B ⁻¹' {m}]) := by
  dsimp only [ForgettingClassicalPFRBinaryEntropy.bias]
  rw [map_measureReal_apply hY (.singleton true),map_measureReal_apply hY (.singleton false)]
  simp only [Measure.real,screened_cell_mass μ A B Y hB h u m,ENNReal.toReal_mul]
  ring

#print axioms ForgettingClassicalPFRPosteriorCell.screened_cell_mass
#print axioms ForgettingClassicalPFRPosteriorCell.screened_cell_bias
end
end ForgettingClassicalPFRPosteriorCell
