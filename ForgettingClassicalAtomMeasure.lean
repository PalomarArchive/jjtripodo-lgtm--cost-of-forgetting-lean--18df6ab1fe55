module

public import CostOfForgettingDefs

public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import ForgettingClassicalFinitePath

@[expose] public section

namespace ForgettingClassicalAtomMeasure
open MeasureTheory Finset Set
attribute [local instance] Classical.propDecidable
open scoped ENNReal BigOperators
noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S]


omit [DecidableEq S] [MeasurableSingletonClass S] in
theorem atomMeasure_apply (w : S → ℝ≥0∞) (U : Set S) (hU : MeasurableSet U) :
    atomMeasure w U = ∑ s ∈ Finset.univ.filter (fun s => s∈U), w s := by
  classical
  rw [atomMeasure,Measure.sum_apply _ hU,tsum_fintype,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s ∈ U <;> simp [Measure.dirac_apply' _ hU,hs]

omit [DecidableEq S] [MeasurableSingletonClass S] in
theorem atomMeasure_prob (w : S → ℝ≥0∞) (hw : ∑ s,w s=1) :
    IsProbabilityMeasure (atomMeasure w) := by
  constructor
  rw [atomMeasure_apply w _ MeasurableSet.univ]
  simpa using hw

abbrev PathSpace (S : Type*) := S × S × S × S × S

def C (s : PathSpace S) := s.1
def A (s : PathSpace S) := s.2.1
def M (s : PathSpace S) := s.2.2.1
def B (s : PathSpace S) := s.2.2.2.1
def Z (s : PathSpace S) := s.2.2.2.2

def pathWeight (π : S → ℝ) (P Q R : ForgettingClassicalFinitePath.K (S := S))
    (s : PathSpace S) : ℝ≥0∞ :=
  ENNReal.ofReal (ForgettingClassicalFinitePath.path π P Q R (C s) (A s) (M s) (B s) (Z s))

def pathMeasure (π : S → ℝ) (P Q R : ForgettingClassicalFinitePath.K (S := S)) :
    Measure (PathSpace S) := atomMeasure (pathWeight π P Q R)

omit [DecidableEq S] [MeasurableSingletonClass S] in
/-- Exact finite measure: every rectangle or single coordinate margin is
read from the original Markov table, not from abstract assumed screens. -/
theorem pathMeasure_apply (π : S → ℝ) (P Q R : ForgettingClassicalFinitePath.K (S := S))
    (U : Set (PathSpace S)) (hU : MeasurableSet U) :
    pathMeasure π P Q R U = ∑ s ∈ Finset.univ.filter (fun s => s∈U), pathWeight π P Q R s :=
  atomMeasure_apply _ _ hU

omit [DecidableEq S] [MeasurableSingletonClass S] in
theorem pathMeasure_prob (π : S → ℝ) (P Q R : ForgettingClassicalFinitePath.K (S := S))
    (hπ₀ : ∀ s,0≤π s) (hP₀ : ∀ s t,0≤P s t)
    (hQ₀ : ∀ s t,0≤Q s t) (hR₀ : ∀ s t,0≤R s t)
    (hπ : ∑ s,π s=1) (hP : ForgettingClassicalFinitePath.rowOne P)
    (hQ : ForgettingClassicalFinitePath.rowOne Q) (hR : ForgettingClassicalFinitePath.rowOne R) :
    IsProbabilityMeasure (pathMeasure π P Q R) := by
  apply atomMeasure_prob
  unfold pathWeight
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · simpa [PathSpace, Fintype.sum_prod_type, A, B, C, M, Z] using congrArg ENNReal.ofReal
      (ForgettingClassicalFinitePath.path_total π P Q R hπ hP hQ hR)
  · intro s _
    exact ForgettingClassicalFinitePath.path_nonneg hπ₀ hP₀ hQ₀ hR₀ _ _ _ _ _

#print axioms ForgettingClassicalAtomMeasure.atomMeasure_apply
#print axioms ForgettingClassicalAtomMeasure.pathMeasure_prob
end
end ForgettingClassicalAtomMeasure
