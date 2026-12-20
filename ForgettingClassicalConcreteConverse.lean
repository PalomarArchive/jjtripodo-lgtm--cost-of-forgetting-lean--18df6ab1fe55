module

public import ForgettingClassicalOrderedBoolCost
public import ForgettingClassicalTwoRowEntropy

/-! Closed source composition of the manuscript's classical bound.
Exact retained signal and cost envelope, with all intermediate premises discharged. -/
@[expose] public section

namespace ForgettingClassicalConcreteConverse
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ProbabilityTheory
open ForgettingClassicalTwoSupport (fibre)
open ForgettingClassicalFixedChannel
open ForgettingClassicalOrderedBoolCost
open ForgettingClassicalTwoRowEntropy
open ForgettingClassicalRelabelTwoRows
open ForgettingClassicalBoolStationary
open ForgettingClassicalPFRFixedObjective (signCode)
open ForgettingClassicalEnvelopeCurvature (H secantL envelopeCandidate bits)
open ForgettingClassicalEnvelopeExplicit (L concrete_lower_envelope)
open ForgettingClassicalFinitePath
open ForgettingClassicalStationaryAssembly (stationaryEntropy)
open ForgettingClassicalRetentionIndex (canonicalRetention)
noncomputable section

theorem bool_table_nonnegative
    {U : Type} [Fintype U] (C : ℝ → ℝ)
    (hC : ConvexOn ℝ (Icc (0:ℝ) 1) C) (h0 : C 0=0)
    (hMinor : ∀ v∈Icc (0:ℝ) 1,C v≤L v)
    (K : Bool → U → ℝ) (h : Bool → ℝ) (t : ℝ) (p : Bool → ℝ)
    (hK : ∀ i u,0≤K i u) (hn : ∀ i,∑ u,K i u=1)
    (hh : ∀ i,h i∈Icc (-1:ℝ) 1) (hp : p∈fibre h t) :
    0≤localObjective K h t ForgettingClassicalBinaryTent.f C p := by
  rcases le_total (h false) (h true) with hOrd | hOrd
  · exact ordered_bool_objective_nonnegative K h p t hK hn hh hp hOrd C hC h0 hMinor
      (fixedInfo_bool_eq_weighted_bias K p hp.1 hp.2.1 hK hn)
  let j : Bool → Bool := Bool.not
  let q := p ∘ j
  let K' := K ∘ j
  let h' := h ∘ j
  have hSum (F : Bool → ℝ) : (∑ b,q b*F (j b)) = ∑ i,p i*F i := by
    simp [q,j,add_comm]
  have hq : q∈fibre h' t := by
    refine ⟨fun b => hp.1 (j b),?_,?_⟩
    · simpa only [mul_one,hp.2.1] using hSum (fun _ => (1:ℝ))
    · exact (hSum h).trans hp.2.2
  have hK' : ∀ i u,0≤K' i u := fun i => hK (j i)
  have hn' : ∀ i,∑ u,K' i u=1 := fun i => hn (j i)
  have H := ordered_bool_objective_nonnegative K' h' q t hK' hn'
    (fun i => hh (j i)) hq (show h' false≤h' true from hOrd) C hC h0 hMinor
    (fixedInfo_bool_eq_weighted_bias K' q hq.1 hq.2.1 hK' hn')
  exact (objective_relabel K h t _ C p j q hSum) ▸ H

/-- One exact autonomous finite chain per horizon. The theorem gives
the stated concrete envelope for the classical converse, in nats and bits;
it does not independently assert attainability or a quantum result. -/
theorem classical_full_reset_bound
    {S : Type} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S]
    (π : S → ℝ) (P : ForgettingClassicalFinitePath.K (S := S))
    (m : ℕ) (hπ₀ : ∀ s,0≤π s) (hπ : ∑ s,π s=1)
    (hP₀ : ∀ a b,0≤P a b) (hP : rowOne P) (hsP : invariant π P)
    (hreset : P^m=reset π)
    (readout : S → Bool) (hbal : ∑ s,π s*signCode (readout s)=0) :
    ∃ θ∈Ioo (0:ℝ) 1,H θ=0 ∧
      let C := envelopeCandidate (θ^4) (secantL θ) L
      let v := canonicalRetention π P m (signCode ∘ readout)
      (m:ℝ)*C v≤stationaryEntropy π ∧
      (m:ℝ)*bits C v≤stationaryEntropy π/Real.log 2 := by
  apply classical_bool_concrete_from_two_support π P m hπ₀ hπ hP₀ hP hsP hreset readout hbal
  intro θ hθ hroot
  obtain ⟨θ₀,_,_,hUnique,hProps⟩ := concrete_lower_envelope
  have he : θ=θ₀ := hUnique θ hθ hroot
  subst θ
  let C := envelopeCandidate (θ₀^4) (secantL θ₀) L
  change _ ∧ C 0=0 ∧ _ ∧ ConvexOn ℝ (Icc (0:ℝ) 1) C ∧ _ ∧
    (∀ v∈Icc (0:ℝ) 1,C v≤L v) ∧ _ at hProps
  exact two_supported_of_bool C
    (bool_table_nonnegative C hProps.2.2.2.1 hProps.2.1 hProps.2.2.2.2.2.1)

#print axioms ForgettingClassicalConcreteConverse.bool_table_nonnegative
#print axioms ForgettingClassicalConcreteConverse.classical_full_reset_bound
end
end ForgettingClassicalConcreteConverse
