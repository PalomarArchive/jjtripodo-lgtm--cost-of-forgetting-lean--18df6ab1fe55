module

public import ForgettingClassicalPFRPosteriorCell
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Sum the honest screened-cell law, then group fibers having equal
actual binary bias. Zero-mass grouped fibers have a multiplied identity;
division is only performed on a positive probability conditioning set.
Source-only. -/
@[expose] public section

namespace ForgettingClassicalPFRPosteriorGrouping
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory
open ForgettingClassicalPFRBinaryEntropy (bias)
noncomputable section

variable {Ω U M : Type*} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace M]
  [MeasurableSingletonClass U] [MeasurableSingletonClass M] [Fintype M]

def cell (A : Ω → U) (B : Ω → M) (u : U) (m : M) : Set Ω :=
  B ⁻¹' {m} ∩ A ⁻¹' {u}

omit [Fintype M] in
theorem cell_union_real (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Ω → U) (B : Ω → M) (hA : Measurable A) (hB : Measurable B)
    (u : U) (s : Finset M) (E : Set Ω) (hE : MeasurableSet E) :
    μ.real ((⋃ m ∈ s, cell A B u m) ∩ E) =
      ∑ m ∈ s, μ.real (cell A B u m ∩ E) := by
  have hd : (↑s : Set M).PairwiseDisjoint (fun m => cell A B u m ∩ E) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hx hx'
    exact hij ((Set.mem_singleton_iff.mp hx.1.1).symm.trans
      (Set.mem_singleton_iff.mp hx'.1.1))
  have hm : ∀ m ∈ s, MeasurableSet (cell A B u m ∩ E) :=
    fun m _ => ((hB (.singleton m)).inter (hA (.singleton u))).inter hE
  have heq : (⋃ m ∈ s, cell A B u m) ∩ E = ⋃ m ∈ s, (cell A B u m ∩ E) := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_iUnion]
    constructor
    · rintro ⟨⟨m,hm,hx⟩,hxe⟩
      exact ⟨m,hm,hx,hxe⟩
    · rintro ⟨m,hm,hx,hxe⟩
      exact ⟨⟨m,hm,hx⟩,hxe⟩
  rw [heq,measureReal_biUnion_finset hd hm]

theorem screened_union_bias (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Ω → U) (B : Ω → M) (Y : Ω → Bool)
    (hA : Measurable A) (hB : Measurable B) (hY : Measurable Y)
    (h : CondIndepFun A Y B μ) (u : U) (s : Finset M) :
    let D := ⋃ m ∈ s, cell A B u m
    μ.real (D ∩ Y ⁻¹' {true}) - μ.real (D ∩ Y ⁻¹' {false}) =
      ∑ m ∈ s, μ.real (cell A B u m)*bias Y (μ[|B ⁻¹' {m}]) := by
  dsimp only
  rw [cell_union_real μ A B hA hB u s _ (hY (.singleton true)),
    cell_union_real μ A B hA hB u s _ (hY (.singleton false)),← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun m _ =>
    ForgettingClassicalPFRPosteriorCell.screened_cell_bias μ A B Y hB hY h u m)

theorem actual_grouped_bias (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Ω → U) (B : Ω → M) (Y : Ω → Bool)
    (hA : Measurable A) (hB : Measurable B) (hY : Measurable Y)
    (h : CondIndepFun A Y B μ) (u : U) (r : ℝ) :
    let H := fun x => bias Y (μ[|B ⁻¹' {B x}])
    let D := (fun x => (A x,H x)) ⁻¹' {(u,r)}
    μ.real (D ∩ Y ⁻¹' {true}) - μ.real (D ∩ Y ⁻¹' {false}) = μ.real D*r := by
  classical
  let v : M → ℝ := fun m => bias Y (μ[|B ⁻¹' {m}])
  let s := Finset.univ.filter (fun m => v m=r)
  let D := (fun x => (A x,v (B x))) ⁻¹' {(u,r)}
  have hD : D = ⋃ m ∈ s, cell A B u m := by
    ext x
    simp only [D,Set.mem_preimage,Set.mem_singleton_iff,Prod.mk.injEq,Set.mem_iUnion,
      s,Finset.mem_filter,Finset.mem_univ,true_and,cell,Set.mem_inter_iff]
    constructor
    · rintro ⟨hu,hr⟩
      exact ⟨B x,hr,rfl,hu⟩
    · rintro ⟨m,hr,hm,hu⟩
      exact ⟨hu,(congrArg v hm).trans hr⟩
  change μ.real (D ∩ Y ⁻¹' {true}) - μ.real (D ∩ Y ⁻¹' {false}) = μ.real D*r
  have hmass : μ.real D = ∑ m ∈ s, μ.real (cell A B u m) := by
    rw [hD]
    simpa only [Set.inter_univ] using cell_union_real μ A B hA hB u s Set.univ MeasurableSet.univ
  have he := screened_union_bias μ A B Y hA hB hY h u s
  change μ.real ((⋃ m ∈ s, cell A B u m) ∩ Y ⁻¹' {true}) -
    μ.real ((⋃ m ∈ s, cell A B u m) ∩ Y ⁻¹' {false}) =
      ∑ m ∈ s, μ.real (cell A B u m)*v m at he
  rw [← hD] at he
  rw [he,hmass,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  rw [(Finset.mem_filter.mp hm).2]

/-- On a positive (A,H) context the measurable coin has exactly the
bias indexed by that context. No arbitrary bounded output is substituted. -/
theorem actual_conditional_grouped_bias (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Ω → U) (B : Ω → M) (Y : Ω → Bool)
    (hA : Measurable A) (hB : Measurable B) (hY : Measurable Y)
    (h : CondIndepFun A Y B μ) (u : U) (r : ℝ) :
    let H := fun x => bias Y (μ[|B ⁻¹' {B x}])
    let D := (fun x => (A x,H x)) ⁻¹' {(u,r)}
    0 < μ.real D → bias Y (μ[|D]) = r := by
  let v : M → ℝ := fun m => bias Y (μ[|B ⁻¹' {m}])
  let D := (fun x => (A x,v (B x))) ⁻¹' {(u,r)}
  have hv : Measurable v := measurable_of_countable v
  have hD : MeasurableSet D := (hA.prodMk (hv.comp hB)) (.singleton (u,r))
  change 0<μ.real D → bias Y (μ[|D])=r
  intro hp
  have hb := actual_grouped_bias μ A B Y hA hB hY h u r
  change μ.real (D ∩ Y ⁻¹' {true}) - μ.real (D ∩ Y ⁻¹' {false}) = μ.real D*r at hb
  unfold bias
  rw [map_measureReal_apply hY (.singleton true),map_measureReal_apply hY (.singleton false)]
  simp only [Measure.real,ProbabilityTheory.cond_apply hD,ENNReal.toReal_mul,
    ENNReal.toReal_inv,← mul_sub]
  change (μ.real D)⁻¹*(μ.real (D ∩ Y ⁻¹' {true})-μ.real (D ∩ Y ⁻¹' {false}))=r
  rw [hb]
  field_simp [hp.ne']

#print axioms ForgettingClassicalPFRPosteriorGrouping.actual_conditional_grouped_bias
#print axioms ForgettingClassicalPFRPosteriorGrouping.cell_union_real
#print axioms ForgettingClassicalPFRPosteriorGrouping.screened_union_bias
#print axioms ForgettingClassicalPFRPosteriorGrouping.actual_grouped_bias
end
end ForgettingClassicalPFRPosteriorGrouping
