module

public import ForgettingQuantumChoiStateProof
public import ForgettingQuantumFrameUnitProof
public import PlatypusUnitaryEntropy
public import Mathlib.LinearAlgebra.Matrix.Kronecker
meta import Mathlib.Tactic.Ring

@[expose] public section

open Matrix
open scoped Matrix Kronecker BigOperators ComplexOrder

namespace ForgettingQuantum
namespace ChoiBasisProof
open ChoiReverseProof ChoiStateProof ReferencePinchEntropyProof
open PlatypusUnitaryEntropy PlatypusTraceExpVariational

def refRotate {N : Type*} [DecidableEq N] (U : Matrix N N ℂ) : Matrix (N×N) (N×N) ℂ :=
  (1 : Matrix N N ℂ) ⊗ₖ Uᵀ

theorem frameUnit_expansion {N : Type*} [Fintype N] [DecidableEq N]
    (U : Matrix N N ℂ) (i j : N) :
    frameUnit U i j = ∑ a, ∑ b, (U a i*star (U b j)) • Matrix.single a b 1 := by
  ext a b
  simp [frameUnit,vecMulVec,Matrix.sum_apply,Matrix.single,ite_and,mul_ite]

theorem refRotate_unitary {N : Type*} [Fintype N] [DecidableEq N]
    (U : Matrix N N ℂ) (hl : Uᴴ*U=1) (hr : U*Uᴴ=1) :
    (refRotate U)ᴴ*refRotate U=1 ∧ refRotate U*(refRotate U)ᴴ=1 := by
  have hlt : (Uᵀ)ᴴ*Uᵀ = 1 := by
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
      ← Matrix.transpose_mul,hr,Matrix.transpose_one]
  have hrt : Uᵀ*(Uᵀ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
      ← Matrix.transpose_mul,hl,Matrix.transpose_one]
  constructor
  · simp only [refRotate,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,one_mul,hlt,Matrix.one_kronecker_one]
  · simp only [refRotate,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,one_mul,hrt,Matrix.one_kronecker_one]

theorem refRotate_cross {N : Type*} [Fintype N] [DecidableEq N]
    (U : Matrix N N ℂ) (A : Matrix (N×N) (N×N) ℂ) (i j : N) :
    crossAt (refRotate U*A*(refRotate U)ᴴ) i j =
      ∑ a, ∑ b, (U a i*star (U b j)) • crossAt A a b := by
  ext x y
  have hL (b a : N) :
      (refRotate U * A) (x,i) (b,a) = ∑ c, U c i * A (x,c) (b,a) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    simp [refRotate, Matrix.one_apply, ite_mul]
  have hR (b a : N) :
      (refRotate U)ᴴ (b,a) (y,j) = if y=b then star (U a j) else 0 := by
    by_cases h : y=b <;> simp [refRotate, h]
  have hEntry :
      (refRotate U*A*(refRotate U)ᴴ) (x,i) (y,j) =
        ∑ b, (∑ a, U a i * A (x,a) (y,b)) * star (U b j) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    simp_rw [hR, hL, mul_ite, mul_zero]
    simp
  change (refRotate U*A*(refRotate U)ᴴ) (x,i) (y,j) =
    (∑ a, ∑ b, (U a i*star (U b j)) • crossAt A a b) x y
  rw [hEntry]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, crossAt, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem refRotate_choi_blocks {N : Type*} [Fintype N] [DecidableEq N]
    (U : Matrix N N ℂ) (Q : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) (c : ℝ) (i j : N) :
    crossAt (refRotate U*choi c Q*(refRotate U)ᴴ) i j =
      (c:ℂ) • Q (frameUnit U i j) := by
  rw [refRotate_cross, frameUnit_expansion]
  simp only [choi_cross,map_sum,map_smul,Finset.smul_sum,smul_smul,mul_comm]

theorem refRotate_choi_diag {N : Type*} [Fintype N] [DecidableEq N]
    (U : Matrix N N ℂ) (Q : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) (c : ℝ) (i : N) :
    blockAt (refRotate U*choi c Q*(refRotate U)ᴴ) i =
      (c:ℂ) • Q (frameUnit U i i) :=
  refRotate_choi_blocks U Q c i i

#print axioms frameUnit_expansion
#print axioms refRotate_unitary
#print axioms refRotate_cross
#print axioms refRotate_choi_diag

end ChoiBasisProof
end ForgettingQuantum
