module

public import ForgettingQuantumKrausFrenkelProof
public import ForgettingQuantumReferencePinchSupportProof
public import ForgettingQuantumReferencePinchEntropyProof
public import ForgettingQuantumReferenceTransportProof
meta import Mathlib.Tactic.Linarith

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace ReferenceLossProof
open PlatypusSpectralEffects PlatypusFrenkelEntropy PlatypusTraceExpVariational
open ReferencePinchEntropyProof ReferencePinchSupportProof KrausFrenkelProof KrausEffectProof

theorem reference_dephasing_loss {N K J : Type*} [Fintype N] [DecidableEq N]
    [Fintype K] [DecidableEq K] [Fintype J]
    (F : J → Matrix N N ℂ) (hTP : (∑ a, (F a)ᴴ*F a) = 1)
    (A : Matrix (N×K) (N×K) ℂ) (hA : A.PosSemidef) :
    matEntropy (refPinch_hermitian (forward_psd (lift F) hA).isHermitian) -
        matEntropy (refPinch_hermitian hA.isHermitian) ≤
      matEntropy (forward_psd (lift F) hA).isHermitian - matEntropy hA.isHermitian := by
  have hker (v : N×K → ℂ) (hv : refPinch A *ᵥ v = 0) : (quad A v).re = 0 := by
    rw [quad_eq_dotProduct,pinch_kernel_le hA v hv,dotProduct_zero]
    rfl
  have hD := kraus_relativeEntropy (lift F) (lift_TP F hTP) hA (pinch_psd hA) hker
  have hD' : entropyDifference (forward (lift F) A) (refPinch (forward (lift F) A))
      (forward_psd (lift F) hA).isHermitian
      (refPinch_hermitian (forward_psd (lift F) hA).isHermitian) ≤
        entropyDifference A (refPinch A) hA.isHermitian (refPinch_hermitian hA.isHermitian) := by
    simpa only [lift_forward_pinch_comm] using hD
  rw [refPinch_entropyDifference,refPinch_entropyDifference] at hD'
  linarith only [hD']

#print axioms reference_dephasing_loss

end ReferenceLossProof
end ForgettingQuantum
