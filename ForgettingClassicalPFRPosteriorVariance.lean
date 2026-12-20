module

public import ForgettingClassicalPFRPosteriorGrouping
public import ForgettingClassicalFixedChannel

/-! Source-only: identify literal screened moments, and normalize any
nonnegative finite joint table into a kernel without positive-row premises. -/
@[expose] public section

namespace ForgettingClassicalPFRPosteriorVariance
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
open ForgettingClassicalPFRBinaryEntropy (bias)
open ForgettingClassicalPFRPosteriorGrouping (cell screened_union_bias)
noncomputable section

variable {Ω U M : Type*} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace M]
  [MeasurableSingletonClass U] [MeasurableSingletonClass M] [Fintype M]

/-- Each true A-posterior moment is the finite weighted sum of latent
row biases. No division by a null A or M mass is needed. -/
theorem actual_outMoment (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Ω → U) (B : Ω → M) (Y : Ω → Bool)
    (hA : Measurable A) (hB : Measurable B) (hY : Measurable Y)
    (h : CondIndepFun A Y B μ) (u : U) :
    μ.real (A ⁻¹' {u}) * bias Y (μ[|A ⁻¹' {u}]) =
      ∑ m, μ.real (cell A B u m)*bias Y (μ[|B ⁻¹' {m}]) := by
  let D := A ⁻¹' {u}
  have hd : MeasurableSet D := hA (.singleton u)
  have hUnion : (⋃ m ∈ (Finset.univ : Finset M), cell A B u m) = D := by
    ext x
    simp only [Set.mem_iUnion,Finset.mem_univ,cell,Set.mem_inter_iff]
    constructor
    · rintro ⟨m,_,hD⟩
      exact hD.2
    · intro hD
      exact ⟨B x,trivial,⟨rfl,hD⟩⟩
  have H := screened_union_bias μ A B Y hA hB hY h u (Finset.univ : Finset M)
  dsimp only at H
  rw [hUnion] at H
  change μ.real D*bias Y (μ[|D]) = _
  by_cases hp : μ D=0
  · have hzero (y : Bool) : μ (D ∩ Y ⁻¹' {y})=0 :=
      le_antisymm ((measure_mono inter_subset_left).trans hp.le) bot_le
    simpa [Measure.real,hp,hzero] using H
  unfold bias
  rw [map_measureReal_apply hY (.singleton true),map_measureReal_apply hY (.singleton false)]
  simp only [Measure.real,ProbabilityTheory.cond_apply hd,ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  have hne : (μ D).toReal≠0 := ENNReal.toReal_ne_zero.mpr ⟨hp,measure_ne_top μ D⟩
  change (μ D).toReal*((μ D).toReal⁻¹*(μ (D ∩ Y ⁻¹' {true})).toReal -
    (μ D).toReal⁻¹*(μ (D ∩ Y ⁻¹' {false})).toReal) = _
  rw [show (μ D).toReal*((μ D).toReal⁻¹*(μ (D ∩ Y ⁻¹' {true})).toReal -
    (μ D).toReal⁻¹*(μ (D ∩ Y ⁻¹' {false})).toReal) =
    (μ (D ∩ Y ⁻¹' {true})).toReal-(μ (D ∩ Y ⁻¹' {false})).toReal by
      field_simp [hne]]
  exact H

/-- Substitute actual moments into the perspective-square formula. Null
A atoms are automatic because the perspective is interpreted over ℝ. -/
theorem actual_secondMoment_perspective [Fintype U]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Ω → U) (B : Ω → M) (Y : Ω → Bool)
    (hA : Measurable A) (hB : Measurable B) (hY : Measurable Y)
    (h : CondIndepFun A Y B μ) :
    ∑ u, ForgettingClassicalFixedChannel.perspective (μ.real (A ⁻¹' {u}))
        (∑ m,μ.real (cell A B u m)*bias Y (μ[|B ⁻¹' {m}])) =
      ∑ u, μ.real (A ⁻¹' {u})*(bias Y (μ[|A ⁻¹' {u}]))^2 := by
  apply Finset.sum_congr rfl
  intro u _
  rw [← actual_outMoment μ A B Y hA hB hY h u]
  unfold ForgettingClassicalFixedChannel.perspective
  by_cases hz : μ.real (A ⁻¹' {u})=0
  · simp [hz]
  · field_simp [hz]

section Normalize
variable {I O : Type*} [Fintype I] [Fintype O] [DecidableEq O]
def rowMass (w : I → O → ℝ) (i : I) : ℝ := ∑ o,w i o
def rowKernel (w : I → O → ℝ) (defaultOutput : O) (i : I) (o : O) : ℝ :=
  if rowMass w i=0 then (if o=defaultOutput then 1 else 0)
  else w i o/rowMass w i

omit [Fintype I] in
/-- Even null input rows have normalized kernels, of arbitrary immaterial
Dirac choice. The factorization is exact for every entry. -/
theorem rowKernel_exact (w : I → O → ℝ) (w₀ : ∀ i o,0≤w i o) (o₀ : O) :
    (∀ i o,0≤rowKernel w o₀ i o) ∧
    (∀ i,∑ o,rowKernel w o₀ i o=1) ∧
    (∀ i o,rowMass w i*rowKernel w o₀ i o=w i o) := by
  classical
  have hp (i : I) : 0≤rowMass w i := Finset.sum_nonneg (fun o _ => w₀ i o)
  have hz (i : I) (o : O) (h : rowMass w i=0) : w i o=0 := by
    apply le_antisymm _ (w₀ i o)
    have hh := Finset.single_le_sum (f := w i) (fun z _ => w₀ i z)
      (Finset.mem_univ o)
    change w i o≤rowMass w i at hh
    exact hh.trans h.le
  refine ⟨?_,?_,?_⟩
  · intro i o
    by_cases h : rowMass w i=0
    · simp only [rowKernel,h,ite_true]
      split <;> norm_num
    · simpa only [rowKernel,h,ite_false] using div_nonneg (w₀ i o) (hp i)
  · intro i
    by_cases h : rowMass w i=0
    · simp [rowKernel,h]
    · simp only [rowKernel,h,ite_false,← Finset.sum_div]
      change rowMass w i/rowMass w i=1
      exact div_self h
  · intro i o
    by_cases h : rowMass w i=0
    · simp [h,hz i o h]
    · simp only [rowKernel,h,ite_false]
      field_simp [h]

#print axioms ForgettingClassicalPFRPosteriorVariance.actual_outMoment
#print axioms ForgettingClassicalPFRPosteriorVariance.actual_secondMoment_perspective
#print axioms ForgettingClassicalPFRPosteriorVariance.rowKernel_exact
/-- Exact fixed-channel variance on the original latent labels. The center
is the actual unconditional sign bias; no h-values have to be distinct. -/
theorem fixedVariance_eq_actual [Fintype U] [DecidableEq U] [DecidableEq M]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Ω → U) (B : Ω → M) (Y : Ω → Bool)
    (hA : Measurable A) (hB : Measurable B) (hY : Measurable Y)
    (hs : CondIndepFun A Y B μ) (u₀ : U) :
    let w := fun m u => μ.real (cell A B u m)
    let h := fun m => bias Y (μ[|B ⁻¹' {m}])
    ForgettingClassicalFixedChannel.fixedVariance (rowKernel w u₀) h
        (bias Y μ) (rowMass w) =
      (∑ u, μ.real (A ⁻¹' {u})*(bias Y (μ[|A ⁻¹' {u}]))^2) - (bias Y μ)^2 := by
  let w := fun m u => μ.real (cell A B u m)
  let h := fun m => bias Y (μ[|B ⁻¹' {m}])
  let p := rowMass w
  let K := rowKernel w u₀
  have hw : ∀ m u,0≤w m u := fun _ _ => measureReal_nonneg
  have hfact : ∀ m u,p m*K m u=w m u := (rowKernel_exact w hw u₀).2.2
  change ForgettingClassicalFixedChannel.fixedVariance K h (bias Y μ) p = _
  unfold ForgettingClassicalFixedChannel.fixedVariance
  congr 1
  rw [← actual_secondMoment_perspective μ A B Y hA hB hY hs]
  apply Finset.sum_congr rfl
  intro u _
  have hu : (⋃ m ∈ (Finset.univ : Finset M), cell A B u m) = A ⁻¹' {u} := by
    ext x
    simp only [Set.mem_iUnion,Finset.mem_univ,cell,Set.mem_inter_iff]
    constructor
    · rintro ⟨m,_,hh⟩
      exact hh.2
    · intro hh
      exact ⟨B x,trivial,⟨rfl,hh⟩⟩
  have hsum : (∑ m,w m u)=μ.real (A ⁻¹' {u}) := by
    have H := ForgettingClassicalPFRPosteriorGrouping.cell_union_real μ A B hA hB u
      Finset.univ Set.univ MeasurableSet.univ
    rw [hu] at H
    simpa only [Set.inter_univ,w] using H.symm
  simp only [ForgettingClassicalFixedChannel.outMass,
    ForgettingClassicalFixedChannel.outMoment,hfact,hsum,w,h]

#print axioms ForgettingClassicalPFRPosteriorVariance.fixedVariance_eq_actual
end Normalize
end
end ForgettingClassicalPFRPosteriorVariance
