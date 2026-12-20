module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

open Matrix
open scoped Matrix

namespace ForgettingQuantum
namespace ChoiReverseProof

noncomputable def choi {N : Type*} [DecidableEq N]
    (c : ℝ) (Q : Matrix N N ℂ → Matrix N N ℂ) : Matrix (N×N) (N×N) ℂ :=
  fun i j => (c:ℂ) * Q (Matrix.single i.2 j.2 1) i.1 j.1

theorem choi_entry_adjoint {N : Type*} [Fintype N] [DecidableEq N]
    (Q Φ : Matrix N N ℂ → Matrix N N ℂ)
    (h : ∀ X Y, (Q X * Y).trace = (X * Φ Y).trace)
    (i j a b : N) :
    Q (Matrix.single i j 1) a b = Φ (Matrix.single b a 1) j i := by
  calc
    _ = (Q (Matrix.single i j 1) * Matrix.single b a 1).trace := by
      simp [Matrix.trace_mul_single]
    _ = (Matrix.single i j 1 * Φ (Matrix.single b a 1)).trace := h _ _
    _ = _ := by rw [Matrix.trace_mul_comm]; simp [Matrix.trace_mul_single]

theorem choi_adjoint_reverse {N : Type*} [Fintype N] [DecidableEq N] (c : ℝ)
    (Q Φ : Matrix N N ℂ → Matrix N N ℂ)
    (h : ∀ X Y, (Q X * Y).trace = (X * Φ Y).trace) :
    choi c Q = Matrix.reindex (Equiv.prodComm N N) (Equiv.prodComm N N) (choi c Φ)ᵀ := by
  ext i j
  change (c:ℂ)*Q (Matrix.single i.2 j.2 1) i.1 j.1 =
    (c:ℂ)*Φ (Matrix.single j.1 i.1 1) j.2 i.2
  rw [choi_entry_adjoint Q Φ h]

#print axioms choi_entry_adjoint
#print axioms choi_adjoint_reverse

end ChoiReverseProof
end ForgettingQuantum
