module

public import ForgettingQuantumFrameUnitProof
public import PlatypusMatrixLogWeights
public import Mathlib.Algebra.Module.LinearMap.Basic

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace PhysicalSpectralTestsProof
open PlatypusUnitaryTesting PlatypusMatrixLogWeights
open ChoiBasisProof

def realTracePair {N : Type*} [Fintype N] :
    Matrix N N ℂ →ₗ[ℝ] Matrix N N ℂ →ₗ[ℝ] ℝ where
  toFun A := {
    toFun := fun B => (A*B).trace.re
    map_add' := fun B C => by simp [mul_add,Matrix.trace_add,Complex.add_re]
    map_smul' := fun r B => by
      simp [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul] }
  map_add' A B := by
    apply LinearMap.ext
    intro C
    change ((A+B)*C).trace.re = (A*C).trace.re+(B*C).trace.re
    rw [add_mul,Matrix.trace_add,Complex.add_re]
  map_smul' r A := by
    apply LinearMap.ext
    intro B
    change ((r • A)*B).trace.re = r*((A*B).trace.re)
    simp [Matrix.smul_mul,Matrix.trace_smul]

theorem expansion_sum_frame_real {N : Type*} [Fintype N]
    (U : Matrix N N ℂ) (a : N → ℝ) :
    expansion U a = ∑ i, a i • frameUnit U i i := by
  have hexp : expansion U a = ∑ i, (a i : ℂ) • frameUnit U i i := by
    ext i j
    simp only [expansion, frameUnit, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      vecMulVec_apply, mul_assoc]
  rw [hexp]
  apply Finset.sum_congr rfl
  intro i _
  ext x y
  rfl

theorem frame_sum_one {N : Type*} [Fintype N] [DecidableEq N]
    (U : Matrix N N ℂ) (hU : U*Uᴴ=1) :
    (∑ i, frameUnit U i i) = 1 := by
  have h : expansion U (fun _ => (1:ℝ)) = 1 := by
    rw [expansion_eq_conjugate]
    simp only [Complex.ofReal_one,Matrix.diagonal_one,mul_one,hU]
  rw [expansion_sum_frame_real] at h
  simpa only [one_smul] using h

theorem frame_sum_first {N : Type*} [Fintype N] [DecidableEq N]
    {B : Matrix N N ℂ} (hB : B.IsHermitian) :
    (∑ i, hB.eigenvalues i • frameUnit hB.eigenvectorUnitary i i) = B := by
  rw [← expansion_sum_frame_real]
  exact spectralMatrix_id hB

theorem frame_sum_second {N : Type*} [Fintype N] [DecidableEq N]
    {B : Matrix N N ℂ} (hB : B.IsHermitian) :
    (∑ i, (hB.eigenvalues i)^2 • frameUnit hB.eigenvectorUnitary i i) = B*B := by
  rw [← expansion_sum_frame_real]
  change spectralMatrix hB (fun x => x^2) = B*B
  simp only [pow_two]
  change spectralMatrix hB (fun x => id x*id x) = B*B
  rw [← spectralMatrix_mul,spectralMatrix_id]

#print axioms realTracePair
#print axioms frame_sum_one
#print axioms frame_sum_first
#print axioms frame_sum_second

end PhysicalSpectralTestsProof
end ForgettingQuantum
