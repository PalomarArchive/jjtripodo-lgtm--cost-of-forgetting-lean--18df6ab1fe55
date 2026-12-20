module

public import ForgettingQuantumChoiReverseProof
public import ForgettingQuantumUniformChoiBlockProof

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace ChoiStateProof
open ChoiReverseProof ReferencePinchEntropyProof ReferenceLossProof KrausFrenkelProof

def crossAt {N K : Type*} (A : Matrix (N×K) (N×K) ℂ) (k l : K) : Matrix N N ℂ :=
  fun i j => A (i,k) (j,l)

theorem crossAt_left_mul {N K : Type*} [Fintype N] [Fintype K] [DecidableEq K]
    (A : Matrix (N×K) (N×K) ℂ) (L : K → Matrix N N ℂ) (k l : K) :
    crossAt (blockDiagonal L * A) k l = L k * crossAt A k l := by
  ext i j
  simp [crossAt, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, ite_mul]

theorem crossAt_right_mul {N K : Type*} [Fintype N] [Fintype K] [DecidableEq K]
    (A : Matrix (N×K) (N×K) ℂ) (R : K → Matrix N N ℂ) (k l : K) :
    crossAt (A * blockDiagonal R) k l = crossAt A k l * R l := by
  ext i j
  simp [crossAt, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, mul_ite]

theorem crossAt_forward_lift {N K J : Type*}
    [Fintype N] [Fintype K] [DecidableEq K] [Fintype J]
    (F : J → Matrix N N ℂ) (A : Matrix (N×K) (N×K) ℂ) (k l : K) :
    crossAt (forward (lift F) A) k l = forward F (crossAt A k l) := by
  unfold forward lift
  have hs (A' : J → Matrix (N×K) (N×K) ℂ) :
      crossAt (∑ a, A' a) k l = ∑ a, crossAt (A' a) k l := by
    ext i j
    simp only [crossAt, Matrix.sum_apply]
  rw [hs]
  simp_rw [blockDiagonal_conjTranspose, crossAt_right_mul, crossAt_left_mul]

theorem choi_cross {N : Type*} [DecidableEq N]
    (c : ℝ) (Q : Matrix N N ℂ → Matrix N N ℂ) (k l : N) :
    crossAt (choi c Q) k l = (c:ℂ) • Q (Matrix.single k l 1) := rfl

theorem choi_forward {N J : Type*}
    [Fintype N] [DecidableEq N] [Fintype J] (F : J → Matrix N N ℂ)
    (Q : Matrix N N ℂ → Matrix N N ℂ) (c : ℝ) :
    forward (lift F) (choi c Q) = choi c (forward F ∘ Q) := by
  ext i j
  have hh (k l : N) :
      crossAt (forward (lift F) (choi c Q)) k l = crossAt (choi c (forward F ∘ Q)) k l := by
    rw [crossAt_forward_lift,choi_cross,choi_cross,forward_smul]
    rfl
  exact congrArg (fun M : Matrix N N ℂ => M i.1 j.1) (hh i.2 j.2)

theorem choi_diagonal_block {N : Type*} [DecidableEq N]
    (c : ℝ) (Q : Matrix N N ℂ → Matrix N N ℂ) (k : N) :
    blockAt (choi c Q) k = (c:ℂ) • Q (Matrix.single k k 1) := rfl

noncomputable def bellVector {N : Type*} [DecidableEq N] (c : ℝ) (i : N×N) : ℂ :=
  if i.1 = i.2 then Real.sqrt c else 0

theorem choi_id_rank_one {N : Type*} [DecidableEq N] {c : ℝ} (hc : 0 ≤ c) :
    choi c (id : Matrix N N ℂ → Matrix N N ℂ) =
      vecMulVec (bellVector c) (star (bellVector c : N×N → ℂ)) := by
  ext i j
  by_cases hi : i.1=i.2 <;> by_cases hj : j.1=j.2
  · simp [choi,bellVector,Matrix.single,vecMulVec,hi,hj,← Complex.ofReal_mul,Real.mul_self_sqrt hc]
  · simp [choi,bellVector,Matrix.single,vecMulVec,hi,hj,Ne.symm hj]
  · simp [choi,bellVector,Matrix.single,vecMulVec,hi,Ne.symm hi,hj]
  · simp [choi,bellVector,Matrix.single,vecMulVec,hi,Ne.symm hi]

theorem choi_id_psd {N : Type*} [Fintype N] [DecidableEq N] {c : ℝ} (hc : 0 ≤ c) :
    (choi c (id : Matrix N N ℂ → Matrix N N ℂ)).PosSemidef := by
  rw [choi_id_rank_one hc]
  exact Matrix.posSemidef_vecMulVec_self_star _

theorem choi_forward_psd {N J : Type*}
    [Fintype N] [DecidableEq N] [Fintype J] (F : J → Matrix N N ℂ)
    (Q : Matrix N N ℂ → Matrix N N ℂ) (c : ℝ) (h : (choi c Q).PosSemidef) :
    (choi c (forward F ∘ Q)).PosSemidef := by
  rw [← choi_forward]
  exact forward_psd (lift F) h

#print axioms crossAt_forward_lift
#print axioms choi_forward
#print axioms choi_id_rank_one
#print axioms choi_id_psd
#print axioms choi_forward_psd

end ChoiStateProof
end ForgettingQuantum
