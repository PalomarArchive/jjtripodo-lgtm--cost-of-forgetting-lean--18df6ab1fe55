module

public import CostOfForgettingDefs

public import ForgettingQuantumFrameMomentCoreProof
public import ForgettingQuantumKrausForwardProof
public import PlatypusMatrixLogWeights
public import ForgettingQuantumKrausPsdSupportProof
public import ForgettingQuantumSpectralMomentProof

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace PhysicalSpectralTestsProof
open PlatypusUnitaryTesting PlatypusMatrixLogWeights
open ChoiBasisProof ChoiStateProof KrausFrenkelProof
open KrausGramProof SpectralMomentProof


noncomputable def forwardRealLinear {N K : Type*} [Fintype N] [Fintype K]
    (F : K → Matrix N N ℂ) : Matrix N N ℂ →ₗ[ℝ] Matrix N N ℂ :=
  (forwardComplexLinear F).restrictScalars ℝ

theorem overlap_psd_nonnegative {N : Type*} [Fintype N] [DecidableEq N]
    {ρ E : Matrix N N ℂ} (hρ : ρ.PosSemidef) (hE : E.PosSemidef) :
    0 ≤ (ρ*E).trace.re := by
  obtain ⟨R,rfl⟩ := psd_factor ρ hρ
  obtain ⟨P,rfl⟩ := psd_factor E hE
  rw [trace_factor_gram P R]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frame_probabilities_physical {N K : Type*}
    [Fintype N] [DecidableEq N] [Fintype K]
    (F : K → Matrix N N ℂ) (hTP : (∑ a, (F a)ᴴ*F a)=1)
    (hU : forward F (1:Matrix N N ℂ)=1)
    {ρ : Matrix N N ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace.re=1)
    (U : Matrix N N ℂ) (hu : U*Uᴴ=1) :
    let p := fun i => (ρ*frameUnit U i i).trace.re
    let q := fun i => (forward F ρ*forward F (frameUnit U i i)).trace.re
    (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧ (∀ i, q i=0 → p i=0) ∧
      (∑ i, p i)=1 ∧ (∑ i, q i)=1 := by
  let E := fun i => frameUnit U i i
  have hE (i : N) : (E i).PosSemidef :=
    Matrix.posSemidef_vecMulVec_self_star _
  have hsum : (∑ i, E i)=1 := frame_sum_one U hu
  have hsumQ : (∑ i, forward F (E i))=1 := by
    have hm := map_sum (forwardComplexLinear F) E Finset.univ
    change forward F (∑ i, E i) = ∑ i, forward F (E i) at hm
    rw [hsum,hU] at hm
    exact hm.symm
  have hp : (∑ i, (ρ*E i).trace.re)=1 := by
    have hh := test_sum Finset.univ realTracePair ρ E
    change (∑ i, (ρ*E i).trace.re) = (ρ*∑ i, E i).trace.re at hh
    simpa only [hsum,mul_one,hρ1] using hh
  have hq : (∑ i, (forward F ρ*forward F (E i)).trace.re)=1 := by
    have hh := test_sum Finset.univ realTracePair (forward F ρ) (fun i => forward F (E i))
    change (∑ i, (forward F ρ*forward F (E i)).trace.re) =
      (forward F ρ*∑ i, forward F (E i)).trace.re at hh
    rw [hsumQ,mul_one,forward_trace F hTP ρ,hρ1] at hh
    exact hh
  exact ⟨fun i => overlap_psd_nonnegative hρ (hE i),
    fun i => kraus_trace_nonnegative F ρ (E i) hρ (hE i),
    fun i hi => kraus_support_actual F ρ (E i) hρ (hE i) hTP hi,hp,hq⟩

#print axioms forwardComplexLinear
#print axioms forwardRealLinear
#print axioms overlap_psd_nonnegative
#print axioms frame_probabilities_physical

end PhysicalSpectralTestsProof
end ForgettingQuantum
