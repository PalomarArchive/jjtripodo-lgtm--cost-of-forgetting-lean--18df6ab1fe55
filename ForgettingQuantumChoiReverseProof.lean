module

public import ForgettingQuantumChoiIndexProof
public import PlatypusTraceExpVariational
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

@[expose] public section

open Matrix
open scoped Matrix

namespace ForgettingQuantum
namespace ChoiReverseProof
open PlatypusTraceExpVariational PlatypusMatrixLogWeights

theorem entropy_charpoly_congr {N : Type*} [Fintype N] [DecidableEq N]
    {A B : Matrix N N ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A.charpoly = B.charpoly) : matEntropy hA = matEntropy hB := by
  have he := (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hA hB).mpr h
  unfold matEntropy
  rw [trace_spectralMatrix,trace_spectralMatrix]
  simp only [spectralWeight_self_eq,he]

theorem choi_adjoint_entropy {N : Type*} [Fintype N] [DecidableEq N] (c : ℝ)
    (Q Φ : Matrix N N ℂ → Matrix N N ℂ)
    (h : ∀ X Y, (Q X * Y).trace = (X * Φ Y).trace)
    (hQ : (choi c Q).IsHermitian) (hΦ : (choi c Φ).IsHermitian) :
    matEntropy hQ = matEntropy hΦ := by
  apply entropy_charpoly_congr hQ hΦ
  rw [choi_adjoint_reverse c Q Φ h,Matrix.charpoly_reindex,Matrix.charpoly_transpose]

#print axioms entropy_charpoly_congr
#print axioms choi_adjoint_entropy

end ChoiReverseProof
end ForgettingQuantum
