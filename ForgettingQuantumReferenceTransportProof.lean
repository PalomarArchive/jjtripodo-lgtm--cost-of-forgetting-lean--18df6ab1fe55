module

public import ForgettingQuantumKrausForwardProof
public import ForgettingQuantumReferencePinchBasicProof

@[expose] public section

open Matrix
open scoped Matrix BigOperators

namespace ForgettingQuantum
namespace ReferenceLossProof
open ReferencePinchEntropyProof KrausFrenkelProof

theorem blockAt_left_mul {N K : Type*} [Fintype N] [Fintype K] [DecidableEq K]
    (A : Matrix (N×K) (N×K) ℂ) (L : K → Matrix N N ℂ) (k : K) :
    blockAt (blockDiagonal L * A) k = L k * blockAt A k := by
  ext i j
  simp [blockAt, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, ite_mul]

theorem blockAt_right_mul {N K : Type*} [Fintype N] [Fintype K] [DecidableEq K]
    (A : Matrix (N×K) (N×K) ℂ) (R : K → Matrix N N ℂ) (k : K) :
    blockAt (A * blockDiagonal R) k = blockAt A k * R k := by
  ext i j
  simp [blockAt, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, mul_ite]

theorem sum_blockDiagonal {N K J : Type*} [DecidableEq K] [Fintype J]
    (A : J → K → Matrix N N ℂ) :
    (∑ a : J, blockDiagonal (A a)) = blockDiagonal (∑ a : J, A a) :=
  (map_sum (blockDiagonalAddMonoidHom N N K ℂ) A Finset.univ).symm

def lift {N K J : Type*} [DecidableEq K] (F : J → Matrix N N ℂ) :
    J → Matrix (N×K) (N×K) ℂ :=
  fun a => blockDiagonal (fun _ : K => F a)

theorem lift_TP {N K J : Type*} [Fintype N] [DecidableEq N] [Fintype K]
    [DecidableEq K] [Fintype J] (F : J → Matrix N N ℂ)
    (hTP : (∑ a, (F a)ᴴ*F a) = 1) :
    (∑ a, (lift (K:=K) F a)ᴴ*lift F a) = 1 := by
  unfold lift
  simp_rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul, sum_blockDiagonal]
  have h : (∑ a : J, fun _ : K => (F a)ᴴ * F a) = (1 : K → Matrix N N ℂ) := by
    funext k
    simpa only [Finset.sum_apply, Pi.one_apply] using hTP
  rw [h,blockDiagonal_one]

theorem blockAt_forward_lift {N K J : Type*}
    [Fintype N] [Fintype K] [DecidableEq K] [Fintype J]
    (F : J → Matrix N N ℂ) (A : Matrix (N×K) (N×K) ℂ) (k : K) :
    blockAt (forward (lift F) A) k = forward F (blockAt A k) := by
  unfold forward lift
  have hs (A' : J → Matrix (N×K) (N×K) ℂ) :
      blockAt (∑ a, A' a) k = ∑ a, blockAt (A' a) k := by
    ext i j
    simp only [blockAt, Matrix.sum_apply]
  rw [hs]
  simp_rw [blockDiagonal_conjTranspose, blockAt_right_mul, blockAt_left_mul]

theorem lift_forward_pinch_comm {N K J : Type*} [Fintype N] [Fintype K]
    [DecidableEq K] [Fintype J]
    (F : J → Matrix N N ℂ) (A : Matrix (N×K) (N×K) ℂ) :
    forward (lift F) (refPinch A) = refPinch (forward (lift F) A) := by
  have hr : refPinch (forward (lift F) A) =
      blockDiagonal (fun k => forward F (blockAt A k)) := by
    unfold refPinch
    congr 1
    funext k
    exact blockAt_forward_lift F A k
  rw [hr]
  unfold forward lift refPinch
  simp_rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul, sum_blockDiagonal]
  congr 1
  funext k
  simp only [Finset.sum_apply]

#print axioms lift_TP
#print axioms blockAt_forward_lift
#print axioms lift_forward_pinch_comm

end ReferenceLossProof
end ForgettingQuantum
