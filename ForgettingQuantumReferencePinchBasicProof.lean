module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Hermitian

@[expose] public section

open Matrix
open scoped Matrix BigOperators

namespace ForgettingQuantum
namespace ReferencePinchEntropyProof

def blockAt {N K : Type*} (A : Matrix (N×K) (N×K) ℂ) (k : K) : Matrix N N ℂ :=
  fun i j => A (i,k) (j,k)

def refPinch {N K : Type*} [DecidableEq K] (A : Matrix (N×K) (N×K) ℂ) :
    Matrix (N×K) (N×K) ℂ := blockDiagonal (blockAt A)

theorem blockAt_hermitian {N K : Type*} {A : Matrix (N×K) (N×K) ℂ}
    (hA : A.IsHermitian) (k : K) : (blockAt A k).IsHermitian :=
  hA.submatrix (fun i : N => (i,k))

theorem refPinch_hermitian {N K : Type*} [DecidableEq N] [DecidableEq K]
    {A : Matrix (N×K) (N×K) ℂ} (hA : A.IsHermitian) : (refPinch A).IsHermitian :=
  Matrix.isHermitian_blockDiagonal_iff.mpr (blockAt_hermitian hA)

theorem trace_against_blockDiagonal {N K : Type*} [Fintype N] [Fintype K] [DecidableEq K]
    (A : Matrix (N×K) (N×K) ℂ) (H : K → Matrix N N ℂ) :
    Matrix.trace (A*blockDiagonal H) = Matrix.trace (refPinch A*blockDiagonal H) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rcases x with ⟨i,k⟩
  rcases y with ⟨j,l⟩
  by_cases h : l = k
  · subst l
    simp [refPinch, blockAt, Matrix.blockDiagonal_apply]
  · rw [Matrix.blockDiagonal_apply_ne H j i h]
    simp

#print axioms blockAt_hermitian
#print axioms refPinch_hermitian
#print axioms trace_against_blockDiagonal

end ReferencePinchEntropyProof
end ForgettingQuantum
