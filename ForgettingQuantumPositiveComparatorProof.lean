module

public import ForgettingQuantumKrausFrenkelProof
public import PlatypusTraceExpVariational
public import Mathlib.Analysis.Matrix.PosDef
meta import Mathlib.Tactic.Linarith

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace QuantumTestLossProof
open PlatypusSpectralEffects PlatypusMatrixLogWeights PlatypusTraceExpVariational
open PlatypusFrenkelEntropy KrausFrenkelProof

theorem positive_comparator_loss {N M K : Type*} [Fintype N] [DecidableEq N]
    [Fintype M] [DecidableEq M] [Fintype K]
    (F : K → Matrix M N ℂ) (hTP : (∑ a, (F a)ᴴ*F a)=1)
    {ρ D : Matrix N N ℂ} (hρ : ρ.PosSemidef) (hD : D.PosDef) :
    (ρ*spectralMatrix hD.isHermitian Real.log).trace.re -
      (forward F ρ*spectralMatrix (forward_psd F hD.posSemidef).isHermitian Real.log).trace.re ≤
      matEntropy (forward_psd F hρ).isHermitian-matEntropy hρ.isHermitian := by
  have hker (v : N → ℂ) (hv : D *ᵥ v = 0) : (quad ρ v).re=0 := by
    have hv0 : v = 0 := hD.mulVec_injective (hv.trans (Matrix.mulVec_zero D).symm)
    subst v
    simp [quad]
  have hd := kraus_relativeEntropy F hTP hρ hD.posSemidef hker
  unfold entropyDifference at hd
  unfold matEntropy
  linarith only [hd]

#print axioms positive_comparator_loss

end QuantumTestLossProof
end ForgettingQuantum
