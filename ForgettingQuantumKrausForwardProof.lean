module

public import CostOfForgettingDefs

public import ForgettingQuantumKrausEffectProof
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace KrausFrenkelProof
open PlatypusSpectralEffects KrausEffectProof


theorem forward_psd {N M K : Type*} [Fintype N] [Fintype M] [Fintype K]
    (F : K → Matrix M N ℂ) {A : Matrix N N ℂ} (hA : A.PosSemidef) :
    (forward F A).PosSemidef :=
  Matrix.posSemidef_sum _ (fun a _ => hA.mul_mul_conjTranspose_same (F a))

theorem forward_trace {N M K : Type*} [Fintype N] [DecidableEq N]
    [Fintype M] [DecidableEq M] [Fintype K]
    (F : K → Matrix M N ℂ) (hTP : (∑ a, (F a)ᴴ*F a) = 1) (A : Matrix N N ℂ) :
    (forward F A).trace.re = A.trace.re := by
  have hp := kraus_pairing F A (1 : Matrix M M ℂ)
  change (A * (∑ a, (F a)ᴴ * (1 : Matrix M M ℂ) * F a)).trace.re =
    ((forward F A) * (1 : Matrix M M ℂ)).trace.re at hp
  simp only [Matrix.mul_one, hTP] at hp
  exact hp.symm

theorem quad_re_nonneg_psd {N : Type*} [Fintype N]
    {A : Matrix N N ℂ} (hA : A.PosSemidef) (v : N → ℂ) :
    0 ≤ (quad A v).re := by
  rw [quad_eq_dotProduct]
  exact (RCLike.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg v)).1

theorem kernel_of_zero_quad {N : Type*} [Fintype N]
    {A : Matrix N N ℂ} (hA : A.PosSemidef) (v : N → ℂ)
    (h : (quad A v).re = 0) : A *ᵥ v = 0 := by
  apply hA.dotProduct_mulVec_zero_iff.mp
  apply Complex.ext
  · simpa only [quad_eq_dotProduct, Complex.zero_re] using h
  · exact (RCLike.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg v)).2

theorem quad_forward_sum {N M K : Type*} [Fintype N] [Fintype M] [Fintype K]
    (F : K → Matrix M N ℂ) (A : Matrix N N ℂ) (v : M → ℂ) :
    (quad (forward F A) v).re = ∑ a, (quad A ((F a)ᴴ *ᵥ v)).re := by
  unfold forward
  rw [quad_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  simpa only [Matrix.conjTranspose_conjTranspose] using
    congrArg Complex.re (quad_kraus A (F a)ᴴ v)

theorem forward_kernel_le_quad {N M K : Type*} [Fintype N] [Fintype M] [Fintype K]
    (F : K → Matrix M N ℂ) {A B : Matrix N N ℂ} (hB : B.PosSemidef)
    (hker : ∀ v : N → ℂ, B *ᵥ v = 0 → (quad A v).re = 0)
    (v : M → ℂ) (hv : forward F B *ᵥ v = 0) :
    (quad (forward F A) v).re = 0 := by
  have h0 : (quad (forward F B) v).re = 0 := by
    rw [quad_eq_dotProduct, hv, dotProduct_zero]
    rfl
  rw [quad_forward_sum] at h0
  rw [quad_forward_sum]
  apply Finset.sum_eq_zero
  intro a _
  apply hker
  apply kernel_of_zero_quad hB
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (fun b _ => quad_re_nonneg_psd hB ((F b)ᴴ *ᵥ v))).mp h0 a (Finset.mem_univ a)

#print axioms forward_psd
#print axioms forward_trace
#print axioms kernel_of_zero_quad
#print axioms forward_kernel_le_quad

end KrausFrenkelProof

namespace ChoiStateProof
open KrausFrenkelProof


#print axioms forward_smul

end ChoiStateProof
end ForgettingQuantum
