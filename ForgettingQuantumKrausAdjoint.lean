module

public import ForgettingQuantumTraceReset
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

@[expose] public section
open Matrix
open scoped BigOperators

namespace ForgettingQuantum
variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [CommSemiring R]

abbrev KrausMat := Matrix ι ι R

def sandwichSum (L M : κ → KrausMat (ι := ι) (R := R)) :
    KrausMat (ι := ι) (R := R) →ₗ[R] KrausMat (ι := ι) (R := R) where
  toFun X := ∑ a, L a * X * M a
  map_add' X Y := by simp only [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    change (∑ a, L a * (c • X) * M a) = c • (∑ a, L a * X * M a)
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem sandwichSum_trace_adjoint (L M : κ → Matrix ι ι R) (A B : Matrix ι ι R) :
    (sandwichSum L M A*B).trace = (A*sandwichSum M L B).trace := by
  change ((∑ a, L a*A*M a)*B).trace = (A*(∑ a, M a*B*L a)).trace
  rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro a _
  calc
    _ = (L a*(A*(M a*B))).trace := by simp only [Matrix.mul_assoc]
    _ = ((A*(M a*B))*L a).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

theorem sandwichSum_trace_preserving (L M : κ → Matrix ι ι R)
    (hTP : (∑ a, M a*L a) = 1) (A : Matrix ι ι R) :
    (sandwichSum L M A).trace = A.trace := by
  have hM : sandwichSum M L (1 : Matrix ι ι R) = 1 := by
    change (∑ a, M a*(1 : Matrix ι ι R)*L a) = (1 : Matrix ι ι R)
    simpa only [mul_one] using hTP
  have h := sandwichSum_trace_adjoint L M A (1 : Matrix ι ι R)
  simpa only [mul_one, hM] using h

theorem kraus_adjoint_reset_traceless (L M : κ → Matrix ι ι R)
    (m : ℕ) (f : Matrix ι ι R → R)
    (hReset : ∀ A, replay (sandwichSum M L) m A = f A • (1 : Matrix ι ι R))
    (B : Matrix ι ι R) (hB : B.trace = 0) :
    replay (sandwichSum L M) m B = 0 :=
  adjoint_reset_annihilates_traceless (sandwichSum L M) (sandwichSum M L)
    (sandwichSum_trace_adjoint L M) m f hReset B hB

#print axioms sandwichSum_trace_adjoint
#print axioms sandwichSum_trace_preserving
#print axioms kraus_adjoint_reset_traceless

end ForgettingQuantum
