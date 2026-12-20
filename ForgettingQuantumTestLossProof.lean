module

public import ForgettingQuantumPositiveComparatorProof
public import ForgettingQuantumFiniteKLGibbsProof
public import PlatypusTraceExpVariational
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace QuantumTestLossProof
open PlatypusSpectralEffects PlatypusMatrixLogWeights PlatypusTraceExpVariational
open PlatypusFrenkelEntropy KrausFrenkelProof FiniteKLGibbsProof

theorem forward_unital_posDef {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K]
    (F : K → Matrix N N ℂ) (hU : forward F (1 : Matrix N N ℂ) = 1)
    {D : Matrix N N ℂ} (hD : D.PosDef) : (forward F D).PosDef := by
  have hPSD := forward_psd F hD.posSemidef
  apply (Matrix.PosSemidef.posDef_iff_mulVec_injective hPSD).2
  have hker (v : N → ℂ) (hv : D *ᵥ v = 0) : (quad (1 : Matrix N N ℂ) v).re=0 := by
    have hv0 : v = 0 := hD.mulVec_injective (hv.trans (Matrix.mulVec_zero D).symm)
    subst v
    simp [quad]
  intro x y hxy
  have hz : forward F D *ᵥ (x-y) = 0 := by rw [Matrix.mulVec_sub,hxy,sub_self]
  have hh := forward_kernel_le_quad F hD.posSemidef hker (x-y) hz
  rw [hU] at hh
  have h0 := kernel_of_zero_quad
    (Matrix.PosDef.posSemidef (Matrix.PosDef.one : (1 : Matrix N N ℂ).PosDef)) (x-y) hh
  rw [Matrix.one_mulVec] at h0
  exact sub_eq_zero.mp h0

theorem trace_log_jensen {N : Type*} [Fintype N] [DecidableEq N]
    {ρ D : Matrix N N ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace.re=1) (hD : D.PosDef) :
    (ρ*spectralMatrix hD.isHermitian Real.log).trace.re ≤
      Real.log ((ρ*D).trace.re) := by
  let w := spectralWeight ρ hD.isHermitian
  have hw (i : N) : 0 ≤ w i := spectralWeight_nonneg hρ hD.isHermitian i
  have hmass : (∑ i, w i)=1 := by
    have h := trace_spectralMatrix ρ hD.isHermitian (fun _ => (1:ℝ))
    simpa only [spectralMatrix_const,Complex.ofReal_one,one_smul,mul_one,one_mul,htr,w] using h.symm
  have hj := finite_log_jensen Finset.univ w hD.isHermitian.eigenvalues
    (fun i _ => hw i) hmass (fun i _ => hD.eigenvalues_pos i)
  conv_rhs => rw [← spectralMatrix_id hD.isHermitian]
  rw [trace_spectralMatrix,trace_spectralMatrix]
  simpa only [mul_comm,w,id_eq] using hj

#print axioms forward_unital_posDef
#print axioms trace_log_jensen

end QuantumTestLossProof
end ForgettingQuantum
