module

public import ForgettingClassicalPFRPosteriorVariance

/-! Literal row masses and latent mean for the original finite M table.
These identities need no stochastic independence; only the variance
identity depended on screening. Source-only. -/
@[expose] public section

namespace ForgettingClassicalPFRLatentMarginal
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
open ForgettingClassicalPFRBinaryEntropy (bias)
open ForgettingClassicalPFRPosteriorGrouping (cell cell_union_real)
open ForgettingClassicalPFRPosteriorVariance (rowMass)
noncomputable section

variable {Ω U M : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
  [MeasurableSpace M] [MeasurableSingletonClass U] [MeasurableSingletonClass M]

theorem actual_rowMass [Fintype U] [Fintype M]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : Ω → U) (B : Ω → M)
    (hA : Measurable A) (hB : Measurable B) (m : M) :
    rowMass (fun m u => μ.real (cell A B u m)) m = μ.real (B ⁻¹' {m}) := by
  have hu : (⋃ u ∈ (Finset.univ : Finset U), cell B A m u) = B ⁻¹' {m} := by
    ext x
    simp only [Set.mem_iUnion,Finset.mem_univ,cell,Set.mem_inter_iff]
    constructor
    · rintro ⟨u,_,hx⟩
      exact hx.2
    · intro hx
      exact ⟨A x,trivial,⟨rfl,hx⟩⟩
  have h := cell_union_real μ B A hB hA m Finset.univ Set.univ MeasurableSet.univ
  rw [hu,Set.inter_univ] at h
  unfold rowMass
  calc
    _ = ∑ u, μ.real (cell B A m u ∩ Set.univ) := by
      apply Finset.sum_congr rfl
      intro u _
      simp only [Set.inter_univ,cell]
      rw [Set.inter_comm]
    _ = _ := h.symm

theorem real_mass_cond (μ : Measure Ω) [IsFiniteMeasure μ] {D E : Set Ω}
    (hD : MeasurableSet D) :
    μ.real D * (μ[|D]).real E = μ.real (D ∩ E) := by
  by_cases hz : μ D=0
  · have hDE : μ (D ∩ E)=0 :=
      le_antisymm ((measure_mono inter_subset_left).trans hz.le) bot_le
    simp [Measure.real,hz,hDE]
  · have hc : (μ D)⁻¹ * μ D=1 :=
      ENNReal.inv_mul_cancel hz (measure_ne_top μ D)
    have hc' : μ D * (μ D)⁻¹=1 := by simpa only [mul_comm] using hc
    simp only [Measure.real,← ENNReal.toReal_mul,ProbabilityTheory.cond_apply hD,
      ← mul_assoc,hc',one_mul]

theorem unconditional_set_split [Fintype M]
    (μ : Measure Ω) [IsFiniteMeasure μ] (B : Ω → M) (hB : Measurable B)
    (E : Set Ω) (hE : MeasurableSet E) :
    (∑ m,μ.real (B ⁻¹' {m} ∩ E))=μ.real E := by
  classical
  let C : M → Set Ω := fun m => B ⁻¹' {m} ∩ E
  have hpair : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact hij ((Set.mem_singleton_iff.mp hi.1).symm.trans
      (Set.mem_singleton_iff.mp hj.1))
  have hu : (⋃ m,C m)=E := by
    ext x
    simp only [C,Set.mem_iUnion,Set.mem_inter_iff]
    constructor
    · rintro ⟨m,_,hx⟩
      exact hx
    · intro hx
      exact ⟨B x,rfl,hx⟩
  have H := measureReal_iUnion_fintype (μ := μ) hpair
    (fun m => (hB (.singleton m)).inter hE) (h' := fun m => measure_ne_top μ (C m))
  rw [hu] at H
  exact H.symm

theorem actual_latent_mean [Fintype U] [Fintype M]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : Ω → U) (B : Ω → M) (Y : Ω → Bool)
    (hA : Measurable A) (hB : Measurable B) (hY : Measurable Y) :
    (∑ m,rowMass (fun m u => μ.real (cell A B u m)) m*bias Y (μ[|B ⁻¹' {m}])) =
      bias Y μ := by
  simp only [actual_rowMass μ A B hA hB,bias,
    map_measureReal_apply hY (.singleton true),map_measureReal_apply hY (.singleton false),
    mul_sub,real_mass_cond μ (hB (.singleton _)),Finset.sum_sub_distrib]
  rw [unconditional_set_split μ B hB (Y ⁻¹' {true}) (hY (.singleton true)),
    unconditional_set_split μ B hB (Y ⁻¹' {false}) (hY (.singleton false))]

theorem actual_latent_mass_one [Fintype U] [Fintype M]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → U) (B : Ω → M)
    (hA : Measurable A) (hB : Measurable B) :
    (∑ m,rowMass (fun m u => μ.real (cell A B u m)) m)=1 := by
  simp only [actual_rowMass μ A B hA hB]
  simpa only [Set.inter_univ,Measure.real,measure_univ,ENNReal.toReal_one] using
    unconditional_set_split μ B hB Set.univ MeasurableSet.univ

#print axioms ForgettingClassicalPFRLatentMarginal.actual_rowMass
#print axioms ForgettingClassicalPFRLatentMarginal.actual_latent_mean
#print axioms ForgettingClassicalPFRLatentMarginal.actual_latent_mass_one
end
end ForgettingClassicalPFRLatentMarginal
