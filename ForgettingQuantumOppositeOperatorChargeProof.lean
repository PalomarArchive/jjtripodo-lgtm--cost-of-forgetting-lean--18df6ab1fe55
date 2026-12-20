module

public import ForgettingQuantumOppositeOperatorCoreProof
public import ForgettingQuantumOppositeWeightedProof

@[expose] public section

open Matrix Set
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace OppositeOperatorChargeProof
open PlatypusTraceExpVariational KrausFrenkelProof
open OppositeCurvatureProof OppositeEndpointProof OppositeWeightedProof

theorem opposite_Kraus_operator_charge {N K : Type*}
    [Fintype N] [DecidableEq N] [Fintype K]
    (F : K → Matrix N N ℂ) (hTP : (∑ a, (F a)ᴴ*F a)=1)
    (hU : forward F (1:Matrix N N ℂ)=1)
    (X : Matrix N N ℂ) (hX : X.IsHermitian) (hX2 : X*X=1)
    {s D : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hD : 0 ≤ D)
    (hDval : D=slopeLog s*s/2-2*binaryShape s) :
    ∃ Γ : Matrix N N ℂ, ∀ (ρ : Matrix N N ℂ) (hρ : ρ.PosSemidef),
      ρ.trace.re=1 → ∀ x : ℝ,
      (slopeLog s*x)*(ρ*X).trace.re -
        (D+2*binaryShape s*|x|+(binaryShape s+D)*x^2+
          x*(forward F ρ*Γ).trace.re) ≤
        matEntropy (forward_psd F hρ).isHermitian-matEntropy hρ.isHermitian := by
  exact opposite_operator_of_weighted_majorant F hTP hU X hX hX2 (slopeLog s)
    (fun x => D+2*binaryShape s*|x|+(binaryShape s+D)*x^2) (fun z hz => opposite_weighted_charge z hz hs hD hDval)

#print axioms opposite_Kraus_operator_charge

end OppositeOperatorChargeProof
end ForgettingQuantum
