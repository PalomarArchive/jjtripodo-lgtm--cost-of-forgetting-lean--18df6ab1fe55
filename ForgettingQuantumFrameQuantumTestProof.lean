module

public import ForgettingQuantumFrameUnitProof
public import ForgettingQuantumTestLossProof
public import ForgettingQuantumFrameSpectralCoreProof
public import PlatypusSpectralComposition
meta import Mathlib.Tactic.Linarith

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace FrameQuantumTestProof
open ChoiBasisProof QuantumTestLossProof KrausFrenkelProof FiniteKLGibbsProof
open PlatypusTraceExpVariational PlatypusUnitaryTesting PlatypusMatrixLogWeights
open PlatypusDiagonalFunctional PlatypusUnitaryEntropy

theorem expansion_sum_frame {N : Type*} [Fintype N] (U : Matrix N N ℂ) (a : N → ℝ) :
    expansion U a = ∑ i, (a i:ℂ) • frameUnit U i i := by
  ext i j
  simp only [expansion,frameUnit,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
    mul_assoc]

theorem forward_sum_smul_expansion {N K : Type*} [Fintype N] [Fintype K]
    (F : K → Matrix N N ℂ) (U : Matrix N N ℂ) (a : N → ℝ) :
    forward F (expansion U a) = ∑ i, (a i:ℂ) • forward F (frameUnit U i i) := by
  calc
    _ = ∑ k, ∑ i, (a i:ℂ) • (F k * frameUnit U i i * (F k)ᴴ) := by
      rw [expansion_sum_frame]
      unfold forward
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = ∑ i, ∑ k, (a i:ℂ) • (F k * frameUnit U i i * (F k)ᴴ) := Finset.sum_comm
    _ = ∑ i, (a i:ℂ) • forward F (frameUnit U i i) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold forward
      rw [Finset.smul_sum]

theorem trace_weighted_test {N J : Type*} [Fintype N] [Fintype J]
    (A : Matrix N N ℂ) (P : J → Matrix N N ℂ) (w : J → ℝ) :
    (A*(∑ j, (w j:ℂ) • P j)).trace.re =
      ∑ j, w j*(A*P j).trace.re := by
  simp only [Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum,Matrix.mul_smul,Matrix.trace_smul,
    smul_eq_mul,Complex.re_ofReal_mul]

theorem trace_expansion_test {N : Type*} [Fintype N]
    (A U : Matrix N N ℂ) (a : N → ℝ) :
    (A*expansion U a).trace.re = ∑ i, a i*(A*frameUnit U i i).trace.re := by
  rw [expansion_sum_frame]
  exact trace_weighted_test A (fun i => frameUnit U i i) a

theorem kraus_entropy_covers_frame_KL {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K]
    (F : K → Matrix N N ℂ) (hTP : (∑ a, (F a)ᴴ*F a)=1)
    (hU : forward F (1 : Matrix N N ℂ)=1)
    {ρ : Matrix N N ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace.re=1)
    (U : Matrix N N ℂ) (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    (p q : N → ℝ)
    (hpE : ∀ i, p i=(ρ*frameUnit U i i).trace.re)
    (hqE : ∀ i, q i=(forward F ρ*forward F (frameUnit U i i)).trace.re)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hsupp : ∀ i, q i=0 → p i=0)
    (hpm : (∑ i, p i)=1) (hqm : (∑ i, q i)=1) :
    (∑ i, p i*(Real.log (p i)-Real.log (q i))) ≤
      matEntropy (forward_psd F hρ).isHermitian - matEntropy hρ.isHermitian := by
  apply finite_KL_from_positive_tests Finset.univ p q _
    (fun i _ => hp i) (fun i _ => hq i) (fun i _ => hsupp i) hpm hqm
  intro a ha
  have hD := expansion_posDef U hu' a (fun i => ha i (Finset.mem_univ _))
  have hQD := forward_unital_posDef F hU hD
  have hρout := (forward_trace F hTP ρ).trans hρ1
  have hvar := positive_comparator_loss F hTP hρ hD
  have hj := trace_log_jensen (forward_psd F hρ) hρout hQD
  have hqlog : (forward F ρ*forward F (expansion U a)).trace.re = ∑ i, q i*a i := by
    rw [forward_sum_smul_expansion,trace_weighted_test]
    simp only [hqE,mul_comm]
  rw [hqlog] at hj
  have hplog : (ρ*spectralMatrix hD.isHermitian Real.log).trace.re =
      ∑ i, p i*Real.log (a i) := by
    rw [expansion_log U hu hu',trace_expansion_test]
    simp only [hpE,mul_comm]
  rw [hplog] at hvar
  linarith only [hvar,hj]

#print axioms expansion_sum_frame
#print axioms forward_sum_smul_expansion
#print axioms trace_expansion_test
#print axioms kraus_entropy_covers_frame_KL

end FrameQuantumTestProof
end ForgettingQuantum
