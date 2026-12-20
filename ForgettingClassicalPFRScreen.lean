module

public import PFR.ForMathlib.ConditionalIndependence
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Finite factorized rows to genuine stochastic conditional independence.
No deterministic substitution. No positive probability assumed on null contexts. -/
@[expose] public section

namespace ForgettingClassicalPFRScreen
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

variable {Ω A B W : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace W] [MeasurableSingletonClass W] [Countable W]
  {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Multiplied rectangle identity implies honest stochastic screening.
Conditioned measures are constructed by the exact PFR/Mathlib operation. -/
theorem condIndepFun_of_cross_rectangles {X : Ω → A} {Y : Ω → B} {C : Ω → W}
    (hC : Measurable C)
    (h : ∀ (w : W) (s : Set A) (t : Set B), MeasurableSet s → MeasurableSet t →
      μ (C ⁻¹' {w} ∩ (X ⁻¹' s ∩ Y ⁻¹' t)) * μ (C ⁻¹' {w}) =
      μ (C ⁻¹' {w} ∩ X ⁻¹' s) * μ (C ⁻¹' {w} ∩ Y ⁻¹' t)) :
    CondIndepFun X Y C μ := by
  rw [condIndepFun_iff, ae_iff_of_countable]
  intro w hw
  let D := C ⁻¹' {w}
  have hm : MeasurableSet D := hC (.singleton w)
  have hz : μ D ≠ 0 := by
    rw [Measure.map_apply hC (.singleton w)] at hw
    exact hw
  have hc : (μ D)⁻¹ * μ D=1 := ENNReal.inv_mul_cancel hz (measure_ne_top μ D)
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s t hs ht
  change μ[(X ⁻¹' s ∩ Y ⁻¹' t) | D] = μ[X ⁻¹' s | D] * μ[Y ⁻¹' t | D]
  rw [ProbabilityTheory.cond_apply hm,ProbabilityTheory.cond_apply hm,ProbabilityTheory.cond_apply hm]
  calc
    (μ D)⁻¹ * μ (D ∩ (X ⁻¹' s ∩ Y ⁻¹' t)) =
        ((μ D)⁻¹ * μ D) * ((μ D)⁻¹ * μ (D ∩ (X ⁻¹' s ∩ Y ⁻¹' t))) := by rw [hc,one_mul]
    _ = ((μ D)⁻¹*(μ D)⁻¹) * (μ (D ∩ (X ⁻¹' s ∩ Y ⁻¹' t))*μ D) := by ac_rfl
    _ = ((μ D)⁻¹*μ (D ∩ X ⁻¹' s)) * ((μ D)⁻¹*μ (D ∩ Y ⁻¹' t)) := by
      rw [show μ (D ∩ (X ⁻¹' s ∩ Y ⁻¹' t))*μ D =
        μ (D ∩ X ⁻¹' s)*μ (D ∩ Y ⁻¹' t) from h w s t hs ht]
      ac_rfl

/-- Once exact path marginal tables are identified with the conditioning
rectangles of their finite PMF, a factorized row checks every rectangle,
not just singletons. The same factors apply to both marginals and total. -/
theorem condIndepFun_of_factorized_finite_marginal
    [Fintype A] [Fintype B] {X : Ω → A} {Y : Ω → B} {C : Ω → W}
    (hC : Measurable C) (L : W → A → ℝ≥0∞) (R : W → B → ℝ≥0∞)
    (hrect : ∀ (w : W) (s : Set A) (t : Set B), MeasurableSet s → MeasurableSet t →
      μ (C ⁻¹' {w} ∩ (X ⁻¹' s ∩ Y ⁻¹' t)) =
        (∑ a ∈ Finset.univ.filter (fun a => a∈s), L w a) *
        (∑ b ∈ Finset.univ.filter (fun b => b∈t), R w b)) :
    CondIndepFun X Y C μ := by
  classical
  apply condIndepFun_of_cross_rectangles hC
  intro w s t hs ht
  have hst := hrect w s t hs ht
  have hsall := hrect w s Set.univ hs MeasurableSet.univ
  have htall := hrect w Set.univ t MeasurableSet.univ ht
  have hall := hrect w Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
  simp only [Set.preimage_univ,Set.inter_univ,Set.univ_inter] at hsall htall hall
  rw [hst,hsall,htall,hall]; ac_rfl

#print axioms ForgettingClassicalPFRScreen.condIndepFun_of_cross_rectangles
#print axioms ForgettingClassicalPFRScreen.condIndepFun_of_factorized_finite_marginal
end
end ForgettingClassicalPFRScreen
