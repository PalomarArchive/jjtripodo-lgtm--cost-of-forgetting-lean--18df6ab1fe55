module

public import ForgettingQuantumOppositeGibbsProof
meta import Mathlib.Tactic.Choose
meta import Mathlib.Tactic.Linarith

@[expose] public section

open Set
open scoped BigOperators

namespace ForgettingQuantum
namespace OppositeWeightedProof
open OppositeCurvatureProof OppositeEndpointProof OppositeGibbsProof

theorem opposite_weighted_charge {N : Type*} [Fintype N]
    (z : N → ℝ) (hz : ∀ i, z i ∈ Icc (-1:ℝ) 1) {s D : ℝ}
    (hs : s ∈ Ioo (0:ℝ) 1) (hD : 0 ≤ D)
    (hDval : D = slopeLog s*s/2-2*binaryShape s) :
    ∃ γ : N → ℝ, ∀ (w : N → ℝ) (x : ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i)=1 →
      (∑ i, w i*Real.log (signPartition (z i) (slopeLog s*x))) ≤
       D+2*binaryShape s*|x|+(binaryShape s+D)*x^2+x*(∑ i, w i*γ i) := by
  choose γ hγ using fun i => quantum_scalar_gibbs_majorant hs (hz i) hD hDval
  refine ⟨γ,fun w x hw hm => ?_⟩
  let C : ℝ := D+2*binaryShape s*|x|+(binaryShape s+D)*x^2
  have hi (i : N) : w i*Real.log (signPartition (z i) (slopeLog s*x)) ≤
      w i*C + x*(w i*γ i) := by
    have hh := mul_le_mul_of_nonneg_left (hγ i x) (hw i)
    dsimp [C]
    nlinarith only [hh]
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset N)) (fun i _ => hi i)
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hm,one_mul] at hh
  exact hh

#print axioms opposite_weighted_charge

end OppositeWeightedProof
end ForgettingQuantum
