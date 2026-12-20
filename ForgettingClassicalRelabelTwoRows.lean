module

public import ForgettingClassicalBoolStationary

/-! Relabel every two-supported latent density as a two-row Boolean table.
Zero-padding handles one positive row and preserves the literal objective. -/
@[expose] public section

namespace ForgettingClassicalRelabelTwoRows
open Set
open ForgettingClassicalTwoSupport (fibre positiveSupport)
open ForgettingClassicalFixedChannel
open ForgettingClassicalBoolStationary (TwoSupportedTableNonnegative)
noncomputable section

variable {I U : Type*} [Fintype I] [DecidableEq I] [Fintype U]

theorem exists_bool_relabel (p : I → ℝ) (hp : ∀ i,0≤p i)
    (ht : ∑ i,p i=1) (hc : (positiveSupport p).card≤2) :
    ∃ (j : Bool → I) (q : Bool → ℝ), (∀ b,0≤q b) ∧
      (∀ F : I → ℝ, (∑ b,q b*F (j b))=∑ i,p i*F i) := by
  classical
  let S := positiveSupport p
  have hout {i : I} (hn : i∉S) : p i=0 := by
    have H : ¬ 0<p i := by simpa [S,positiveSupport] using hn
    exact le_antisymm (le_of_not_gt H) (hp i)
  have hs (F : I → ℝ) :
      (∑ i ∈ S,p i*F i)=∑ i,p i*F i := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    rw [hout hi,zero_mul]
  have hn : S.card≠0 := by
    intro hz
    have H := hs (fun _ => (1:ℝ))
    rw [Finset.card_eq_zero.mp hz] at H
    simp [ht] at H
  have hcase : S.card=1 ∨ S.card=2 := by
    change S.card≤2 at hc
    omega
  rcases hcase with hOne | hTwo
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hOne
    refine ⟨fun _ => i,fun b => if b then p i else 0,?_,?_⟩
    · intro b
      cases b <;> simp [hp]
    · intro F
      have H := hs F
      rw [hi] at H
      simpa [Fintype.sum_bool] using H
  · obtain ⟨i,k,hik,hikSet⟩ := Finset.card_eq_two.mp hTwo
    refine ⟨fun b => if b then k else i,fun b => if b then p k else p i,?_,?_⟩
    · intro b
      cases b <;> simp [hp]
    · intro F
      have H := hs F
      rw [hikSet, Finset.sum_insert (by simp [hik]),Finset.sum_singleton] at H
      simpa [Fintype.sum_bool,add_comm] using H

omit [DecidableEq I] in
theorem objective_relabel (K : I → U → ℝ) (h : I → ℝ) (t : ℝ)
    (f C : ℝ → ℝ) (p : I → ℝ) (j : Bool → I) (q : Bool → ℝ)
    (hs : ∀ F : I → ℝ, (∑ b,q b*F (j b))=∑ i,p i*F i) :
    localObjective (fun b => K (j b)) (h ∘ j) t f C q =
      localObjective K h t f C p := by
  have hM : outMass (fun b => K (j b)) q = outMass K p :=
    funext (fun u => hs (fun i => K i u))
  have hN : outMoment (fun b => K (j b)) (h ∘ j) q = outMoment K h p := by
    funext u
    simpa only [outMoment,Function.comp_apply,mul_assoc] using hs (fun i => K i u*h i)
  unfold localObjective fixedInfo fixedVariance
  rw [hM,hN]
  simp only [Function.comp_apply]
  have hEnt : (∑ b,q b*tableEntropy (K (j b))) = ∑ i,p i*tableEntropy (K i) :=
    hs (fun i => tableEntropy (K i))
  have hF : (∑ b,q b*f (h (j b))) = ∑ i,p i*f (h i) :=
    hs (fun i => f (h i))
  rw [hEnt,hF]

/-- Exact last lift; only the Bool table bound is required. -/
theorem two_supported_of_bool (C : ℝ → ℝ)
    (hBool : ∀ (K : Bool → U → ℝ) (h : Bool → ℝ) (t : ℝ) (q : Bool → ℝ),
      (∀ i u,0≤K i u) → (∀ i,∑ u,K i u=1) →
      (∀ i,h i∈Icc (-1:ℝ) 1) → q∈fibre h t →
      0≤localObjective K h t ForgettingClassicalBinaryTent.f C q) :
    TwoSupportedTableNonnegative I U C := by
  intro K h t p hK hnorm hh hp hcard
  obtain ⟨j,q,hq,hSum⟩ := exists_bool_relabel p hp.1 hp.2.1 hcard
  have hqMean : q∈fibre (h ∘ j) t := by
    refine ⟨hq,?_,?_⟩
    · simpa only [mul_one,hp.2.1] using hSum (fun _ => (1:ℝ))
    · exact (hSum h).trans hp.2.2
  have H := hBool (fun b => K (j b)) (h ∘ j) t q
    (fun b => hK (j b)) (fun b => hnorm (j b)) (fun b => hh (j b)) hqMean
  rwa [objective_relabel K h t _ C p j q hSum] at H

#print axioms ForgettingClassicalRelabelTwoRows.exists_bool_relabel
#print axioms ForgettingClassicalRelabelTwoRows.objective_relabel
#print axioms ForgettingClassicalRelabelTwoRows.two_supported_of_bool
end
end ForgettingClassicalRelabelTwoRows
