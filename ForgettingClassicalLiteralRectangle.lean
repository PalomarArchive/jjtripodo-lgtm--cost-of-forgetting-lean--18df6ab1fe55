module

public import ForgettingClassicalAtomMeasure
public import ForgettingClassicalPFRScreen
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

namespace ForgettingClassicalLiteralRectangle
open MeasureTheory ProbabilityTheory Filter Set
open ForgettingClassicalAtomMeasure ForgettingClassicalPFRScreen
open scoped ENNReal BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq
noncomputable section

variable {Ω X Y W V : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]

/-- Exact grouping of the finite atoms by an observed tuple. -/
def grouped (w : Ω → ℝ≥0∞) [DecidableEq V] (f : Ω → V) (v : V) : ℝ≥0∞ :=
  ∑ x ∈ Finset.univ.filter (fun x => f x=v), w x

omit [MeasurableSingletonClass Ω] in
theorem atom_preimage_grouped [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [DecidableEq V] (w : Ω → ℝ≥0∞) (f : Ω → V) (hf : Measurable f) (U : Set V)
    (hU : MeasurableSet U) :
    atomMeasure w (f ⁻¹' U) = ∑ v ∈ Finset.univ.filter (fun v => v∈U), grouped w f v := by
  rw [atomMeasure_apply _ _ (hf hU)]
  unfold grouped
  symm
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage] using
    (Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset Ω)
      (Finset.univ.filter fun v : V => v∈U) f w)

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem grouped_ofReal [DecidableEq V] (w : Ω → ℝ) (hw : ∀ x,0≤w x)
    (f : Ω → V) (v : V) :
    grouped (ENNReal.ofReal ∘ w) f v =
      ENNReal.ofReal (∑ x ∈ Finset.univ.filter (fun x => f x=v), w x) := by
  unfold grouped
  rw [ENNReal.ofReal_sum_of_nonneg]
  · rfl
  · exact fun i _ => hw i

omit [MeasurableSingletonClass Ω] in
/-- No rectangle assumptions beyond the exact grouped singleton weights.
This is the missing measure-level conversion, obtained by summing the
literal filter grouping on a product rectangle. -/
theorem factor_rectangles_of_grouped (w : Ω → ℝ≥0∞) (C : Ω → W) (A : Ω → X) (B : Ω → Y)
    (hC : Measurable C) (hA : Measurable A) (hB : Measurable B)
    (L : W → X → ℝ≥0∞) (R : W → Y → ℝ≥0∞)
    (hpoint : ∀ c a b,
      (letI := Classical.decEq (W × X × Y)
       grouped w (fun s => (C s,A s,B s)) (c,a,b)) = L c a * R c b) :
    ∀ (c : W) (s : Set X) (t : Set Y), MeasurableSet s → MeasurableSet t →
      atomMeasure w (C ⁻¹' {c} ∩ (A ⁻¹' s ∩ B ⁻¹' t)) =
        (∑ a ∈ Finset.univ.filter (fun a => a∈s),L c a) *
        (∑ b ∈ Finset.univ.filter (fun b => b∈t),R c b) := by
  intro c s t hs ht
  let F := fun x : Ω => (C x,A x,B x)
  let U : Set (W × X × Y) := {c} ×ˢ (s ×ˢ t)
  have pre : F ⁻¹' U = C ⁻¹' {c} ∩ (A ⁻¹' s ∩ B ⁻¹' t) := by
    ext x
    rfl
  rw [← pre,atom_preimage_grouped w F (hC.prodMk (hA.prodMk hB)) U
    ((MeasurableSet.singleton c).prod (hs.prod ht))]
  have hFin :
      Finset.univ.filter (fun v : W × X × Y => v∈U) =
        ({c} : Finset W) ×ˢ ((Finset.univ.filter (fun a => a∈s)) ×ˢ
          (Finset.univ.filter (fun b => b∈t))) := by
    ext x
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_prod,
      Set.mem_singleton_iff, Finset.mem_product, Finset.mem_singleton]
  have hSum :
      (∑ v ∈ Finset.univ.filter (fun v : W × X × Y => v ∈ U), grouped w F v) =
      ∑ v ∈ ({c} : Finset W) ×ˢ ((Finset.univ.filter (fun a => a ∈ s)) ×ˢ
          (Finset.univ.filter (fun b => b ∈ t))), grouped w F v :=
    Finset.sum_congr hFin (fun _ _ => rfl)
  refine Eq.trans ?_ (hSum.trans ?_)
  · apply Finset.sum_congr
    · ext v
      simp only [Finset.mem_filter]
    · intro v _
      rfl
  rw [Finset.sum_product, Finset.sum_singleton, Finset.sum_product]
  have hpt (a : X) (b : Y) : grouped w F (c,a,b) = L c a * R c b := by
    calc
      _ = @grouped Ω (W × X × Y) _ w (Classical.decEq (W × X × Y)) F (c,a,b) := by
        unfold grouped
        apply Finset.sum_congr
        · ext x
          simp only [Finset.mem_filter]
        · intro x _
          rfl
      _ = _ := hpoint c a b
  simp_rw [hpt]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]

omit [MeasurableSingletonClass Ω] in
/-- Stochastic conditional independence of the actual atom measure,
provided only the finite tabulated product formula on its fibers. -/
theorem stochastic_screen_of_grouped (w : Ω → ℝ≥0∞) (hprob : ∑ x,w x=1)
    (C : Ω → W) (A : Ω → X) (B : Ω → Y)
    (hC : Measurable C) (hA : Measurable A) (hB : Measurable B)
    (L : W → X → ℝ≥0∞) (R : W → Y → ℝ≥0∞)
    (hpoint : ∀ c a b,
      (letI := Classical.decEq (W × X × Y)
       grouped w (fun s => (C s,A s,B s)) (c,a,b)) = L c a*R c b) :
    CondIndepFun A B C (atomMeasure w) := by
  let _ := atomMeasure_prob w hprob
  exact condIndepFun_of_factorized_finite_marginal hC L R
    (factor_rectangles_of_grouped w C A B hC hA hB L R hpoint)

#print axioms ForgettingClassicalLiteralRectangle.atom_preimage_grouped
#print axioms ForgettingClassicalLiteralRectangle.factor_rectangles_of_grouped
#print axioms ForgettingClassicalLiteralRectangle.stochastic_screen_of_grouped
end
end ForgettingClassicalLiteralRectangle
