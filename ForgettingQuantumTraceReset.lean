module

public import ForgettingQuantumCutCancellation
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section
open Matrix

namespace ForgettingQuantum

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]

def tracePair (A B : Matrix ι ι R) : R := (A*B).trace

def traceProbe (i j : ι) : Matrix ι ι R := Matrix.single i j 1

theorem trace_mul_traceProbe (A : Matrix ι ι R) (i j : ι) :
    (A*traceProbe i j).trace = A j i := by
  simp [traceProbe, Matrix.trace_mul_single]

theorem trace_mul_right_separates (U V : Matrix ι ι R)
    (h : ∀ Y : Matrix ι ι R, (U*Y).trace = (V*Y).trace) : U = V := by
  ext i j
  simpa only [trace_mul_traceProbe] using h (traceProbe j i)

theorem trace_mul_right_annihilates (U : Matrix ι ι R)
    (h : ∀ Y : Matrix ι ι R, (U*Y).trace = 0) : U = 0 := by
  apply trace_mul_right_separates U 0
  intro Y
  simpa only [zero_mul, Matrix.trace_zero] using h Y

theorem adjoint_reset_annihilates_traceless
    (L Q : Matrix ι ι R →ₗ[R] Matrix ι ι R)
    (hAdj : ∀ A B : Matrix ι ι R, (L A*B).trace = (A*Q B).trace)
    (m : ℕ) (f : Matrix ι ι R → R)
    (hReset : ∀ A, replay Q m A = (f A) • (1 : Matrix ι ι R))
    (B : Matrix ι ι R) (hB : B.trace = 0) : replay L m B = 0 := by
  apply trace_mul_right_annihilates
  intro A
  calc
    (replay L m B*A).trace = (B*replay Q m A).trace :=
      replay_adjoint L Q tracePair hAdj m B A
    _ = 0 := by rw [hReset, Matrix.mul_smul, mul_one, Matrix.trace_smul, hB, smul_zero]

#print axioms trace_mul_traceProbe
#print axioms trace_mul_right_separates
#print axioms trace_mul_right_annihilates
#print axioms adjoint_reset_annihilates_traceless

end ForgettingQuantum
