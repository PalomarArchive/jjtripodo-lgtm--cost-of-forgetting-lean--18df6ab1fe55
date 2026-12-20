module

public import PlatypusBlockEntropy
public import PlatypusFrenkelEntropy
public import ForgettingQuantumReferencePinchBasicProof
meta import Mathlib.Tactic.Ring

@[expose] public section

open Matrix
open scoped Matrix BigOperators

namespace ForgettingQuantum
namespace ReferencePinchEntropyProof
open PlatypusBlockEntropy PlatypusMatrixLogWeights PlatypusTraceExpVariational
open PlatypusFrenkelEntropy

theorem refPinch_entropyDifference {N K : Type*} [Fintype N] [DecidableEq N]
    [Fintype K] [DecidableEq K] (A : Matrix (N×K) (N×K) ℂ) (hA : A.IsHermitian) :
    entropyDifference A (refPinch A) hA (refPinch_hermitian hA) =
      matEntropy (refPinch_hermitian hA) - matEntropy hA := by
  have hlog : spectralMatrix (refPinch_hermitian hA) Real.log =
      blockDiagonal (fun k => spectralMatrix (blockAt_hermitian hA k) Real.log) :=
    spectral_block (blockAt A) (blockAt_hermitian hA) Real.log
  unfold entropyDifference matEntropy
  rw [hlog, trace_against_blockDiagonal]
  ring

#print axioms refPinch_entropyDifference

end ReferencePinchEntropyProof
end ForgettingQuantum
