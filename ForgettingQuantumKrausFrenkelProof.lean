module

public import ForgettingQuantumKrausForwardProof
public import PlatypusFrenkelDPI

@[expose] public section

open Matrix Set
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace KrausFrenkelProof
open PlatypusSpectralEffects PlatypusMatrixLogWeights PlatypusUnitaryTesting
open PlatypusFrenkelEntropy PlatypusFrenkelDPI KrausEffectProof

theorem spectral_supported_of_quad {N : Type*} [Fintype N] [DecidableEq N]
    {A B : Matrix N N ℂ} (hB : B.PosSemidef)
    (hker : ∀ v : N → ℂ, B *ᵥ v = 0 → (quad A v).re = 0)
    (i : N) (hi : hB.isHermitian.eigenvalues i = 0) :
    spectralWeight A hB.isHermitian i = 0 := by
  apply hker
  apply kernel_of_zero_quad hB
  change spectralWeight B hB.isHermitian i = 0
  rw [spectralWeight_self_eq,hi]

theorem kraus_relativeEntropy {N M K : Type*} [Fintype N] [DecidableEq N]
    [Fintype M] [DecidableEq M] [Fintype K]
    (F : K → Matrix M N ℂ) (hTP : (∑ a, (F a)ᴴ*F a) = 1)
    {A B : Matrix N N ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hker : ∀ v : N → ℂ, B *ᵥ v = 0 → (quad A v).re = 0) :
    entropyDifference (forward F A) (forward F B)
      (forward_psd F hA).isHermitian (forward_psd F hB).isHermitian ≤
        entropyDifference A B hA.isHermitian hB.isHermitian := by
  apply relativeEntropy_postprocess hA hB (forward_psd F hA) (forward_psd F hB)
  · exact spectral_supported_of_quad hB hker
  · exact spectral_supported_of_quad (forward_psd F hB) (forward_kernel_le_quad F hB hker)
  · exact forward_trace F hTP A
  · intro P hP
    exact ⟨∑ a, (F a)ᴴ*P*F a, kraus_effect F hTP hP,
      kraus_pairing F A P, kraus_pairing F B P⟩

#print axioms spectral_supported_of_quad
#print axioms kraus_relativeEntropy

end KrausFrenkelProof
end ForgettingQuantum
