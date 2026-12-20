module

public import ForgettingQuantumPhysicalSpectralTestsProof
public import ForgettingQuantumFrameQuantumTestProof
public import ForgettingQuantumFirstChargeAssemblyProof

@[expose] public section

open Matrix Set
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace FirstQuantumAverageProof
open PlatypusSpectralComposition PlatypusTraceExpVariational
open ChoiBasisProof ChoiStateProof FrameQuantumTestProof KrausFrenkelProof PhysicalSpectralTestsProof
open SpectralMomentProof FirstChargeAssemblyProof ScalarPrimitivesProof

theorem first_quantum_average_charge {N K I : Type*}
    [Fintype N] [DecidableEq N] [Fintype K] [Fintype I]
    (F : K → Matrix N N ℂ) (hTP : (∑ a, (F a)ᴴ*F a)=1)
    (hU : forward F (1:Matrix N N ℂ)=1)
    (ρ : I → Matrix N N ℂ) (hρ : ∀ i, (ρ i).PosSemidef) (hρ1 : ∀ i, (ρ i).trace.re=1)
    (α : I → ℝ) (hα : ∀ i, 0 ≤ α i) (c : ℝ)
    (hAvg : (∑ i, α i • ρ i) = (c:ℂ) • (1:Matrix N N ℂ))
    (B : Matrix N N ℂ) (hB : B.IsHermitian) (hQB : forward F B=0)
    (t : I → ℝ) (ht : ∀ i, (ρ i*B).trace.re=t i)
    (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    (∑ i, α i*(2*|t i|/s))*(J s/s^2) -
        ((c*(B*B).trace.re)/s^2)*(h s 1/(2*s)) +
        (∑ i, α i*((t i)^2/s^2))*(L s/s^4) ≤
      ∑ i, α i*(matEntropy (forward_psd F (hρ i)).isHermitian - matEntropy (hρ i).isHermitian) := by
  let E := fun j : N => frameUnit (↑hB.eigenvectorUnitary : Matrix N N ℂ) j j
  let p := fun i j => (ρ i*E j).trace.re
  let q := fun i j => (forward F (ρ i)*forward F (E j)).trace.re
  let τstate := (c:ℂ) • (1:Matrix N N ℂ)
  have hτ : forward F τstate=τstate := by simp only [τstate,forward_smul,hU]
  have htr (X : Matrix N N ℂ) : realTracePair (forwardRealLinear F X) (1:Matrix N N ℂ) =
      realTracePair X (1:Matrix N N ℂ) := by
    change (forward F X*1).trace.re=(X*1).trace.re
    simpa only [mul_one] using forward_trace F hTP X
  have h1 (i : I) : realTracePair (ρ i) (1:Matrix N N ℂ)=1 := by
    change (ρ i*1).trace.re=1
    simpa only [mul_one] using hρ1 i
  have hm (i : I) : realTracePair (ρ i) B=t i := ht i
  have hv : realTracePair τstate (B*B)=c*(B*B).trace.re := by
    change (((c:ℂ) • (1:Matrix N N ℂ))*(B*B)).trace.re=_
    rw [Matrix.smul_mul,one_mul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  have hvQ : realTracePair τstate (forwardRealLinear F (B*B))=c*(B*B).trace.re := by
    change (((c:ℂ) • (1:Matrix N N ℂ))*forward F (B*B)).trace.re=_
    rw [Matrix.smul_mul,one_mul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul,
      forward_trace F hTP]
  have hspectral := calibrated_spectral_tests Finset.univ Finset.univ realTracePair
    (forwardRealLinear F) ρ E α hB.eigenvalues (1:Matrix N N ℂ) B (B*B) τstate t
    (c*(B*B).trace.re) (frame_sum_one _ (star_right hB)) (frame_sum_first hB)
    (frame_sum_second hB) hU hQB (fun i _ => h1 i) (fun i _ => hm i) htr hAvg hτ hv hvQ
  obtain ⟨_hpm,_hqm,hbp,hbq,hvp,hvq⟩ := hspectral
  have laws (i : I) :=
    frame_probabilities_physical F hTP hU (hρ i) (hρ1 i) hB.eigenvectorUnitary (star_right hB)
  have hfirst := calibrated_first_charge Finset.univ Finset.univ α p q hB.eigenvalues t s
    (c*(B*B).trace.re) hs hs' (fun i _ => hα i)
    (fun i _ j _ => (laws i).1 j) (fun i _ j _ => (laws i).2.1 j)
    (fun i _ j _ => (laws i).2.2.1 j) (fun i _ => (laws i).2.2.2.1)
    (fun i _ => (laws i).2.2.2.2) hbp hbq hvp hvq
  refine hfirst.trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hα i))
  exact kraus_entropy_covers_frame_KL F hTP hU (hρ i) (hρ1 i) hB.eigenvectorUnitary
    (star_left hB) (star_right hB) (p i) (q i) (fun _ => rfl) (fun _ => rfl)
    (laws i).1 (laws i).2.1 (laws i).2.2.1 (laws i).2.2.2.1 (laws i).2.2.2.2

#print axioms first_quantum_average_charge

end FirstQuantumAverageProof
end ForgettingQuantum
