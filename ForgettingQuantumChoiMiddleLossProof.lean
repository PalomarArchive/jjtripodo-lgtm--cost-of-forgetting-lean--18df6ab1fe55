module

public import ForgettingQuantumChoiBasisProof

@[expose] public section

open Matrix
open scoped Matrix Kronecker BigOperators ComplexOrder

namespace ForgettingQuantum
namespace ChoiMiddleLossProof
open ChoiReverseProof ChoiStateProof ChoiBasisProof ReferenceLossProof KrausFrenkelProof
open ReferencePinchEntropyProof UniformChoiBlockProof PlatypusUnitaryEntropy PlatypusTraceExpVariational

theorem frameProjector_psd {N : Type*} (U : Matrix N N ℂ) (i : N) :
    (frameUnit U i i).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

theorem frameProjector_trace {N : Type*} [Fintype N] [DecidableEq N]
    (U : Matrix N N ℂ) (hu : Uᴴ*U=1) (i : N) :
    (frameUnit U i i).trace = 1 := by
  have h := congrArg (fun M : Matrix N N ℂ => M i i) hu
  simpa only [frameUnit,Matrix.vecMulVec_apply,Matrix.trace,Matrix.diag,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_eq,mul_comm] using h

theorem lift_refRotate_comm {N J : Type*} [Fintype N] [DecidableEq N]
    (F : J → Matrix N N ℂ) (U : Matrix N N ℂ) (a : J) :
    lift (K:=N) F a * refRotate U = refRotate U * lift F a := by
  unfold lift refRotate
  rw [← Matrix.kronecker_one]
  simp only [← Matrix.mul_kronecker_mul,mul_one,one_mul]

theorem referenceRotate_forward_comm {N J : Type*}
    [Fintype N] [DecidableEq N] [Fintype J]
    (F : J → Matrix N N ℂ) (U : Matrix N N ℂ) (A : Matrix (N×N) (N×N) ℂ) :
    forward (lift F) (refRotate U*A*(refRotate U)ᴴ) =
      refRotate U*forward (lift F) A*(refRotate U)ᴴ := by
  let V := refRotate U
  unfold forward
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  have hl : lift F a * V = V * lift F a := lift_refRotate_comm F U a
  have hr : Vᴴ*(lift F a)ᴴ = (lift F a)ᴴ*Vᴴ := by
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hl
  calc
    _ = (lift F a*V)*A*(Vᴴ*(lift F a)ᴴ) := by simp only [V, Matrix.mul_assoc]
    _ = (V*lift F a)*A*((lift F a)ᴴ*Vᴴ) := by rw [hl,hr]
    _ = _ := by simp only [V, Matrix.mul_assoc]

theorem arbitrary_middle_basis_loss {N J : Type*}
    [Fintype N] [DecidableEq N] [Fintype J]
    (F : J → Matrix N N ℂ) (hTP : (∑ a, (F a)ᴴ*F a) = 1)
    (U : Matrix N N ℂ) (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    (Q : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ)
    (hQp : ∀ A : Matrix N N ℂ, A.PosSemidef → (Q A).PosSemidef)
    (hQt : ∀ A : Matrix N N ℂ, (Q A).trace = A.trace)
    (c : ℝ) (hc : 0 < c) (hC : (choi c Q).PosSemidef) :
    c*(∑ i, (matEntropy (forward_psd F (hQp _ (frameProjector_psd U i))).isHermitian -
      matEntropy (hQp _ (frameProjector_psd U i)).isHermitian)) ≤
      matEntropy (forward_psd (lift F) hC).isHermitian - matEntropy hC.isHermitian := by
  let V := refRotate U
  let A := choi c Q
  let A' := V*A*Vᴴ
  let R := fun i => Q (frameUnit U i i)
  have hA' : A'.PosSemidef := hC.mul_mul_conjTranspose_same V
  have hR (i : N) : (R i).PosSemidef := hQp _ (frameProjector_psd U i)
  have ht (i : N) : (R i).trace.re=1 := by
    change (Q (frameUnit U i i)).trace.re = 1
    rw [hQt,frameProjector_trace U hu]
    rfl
  have hb (i : N) : blockAt A' i = (c:ℂ) • R i := refRotate_choi_diag U Q c i
  have huV := refRotate_unitary U hu hu'
  have hEnt : matEntropy hA'.isHermitian = matEntropy hC.isHermitian :=
    entropy_unitary hC.isHermitian hA'.isHermitian huV.1 huV.2
  have hEntNext : matEntropy (forward_psd (lift F) hA').isHermitian =
      matEntropy (forward_psd (lift F) hC).isHermitian := by
    have hps := forward_psd (lift F) hC
    have hm : (V * forward (lift F) A * Vᴴ).IsHermitian :=
      (hps.mul_mul_conjTranspose_same V).isHermitian
    calc
      _ = matEntropy hm := entropy_congr _ _ (referenceRotate_forward_comm F U A)
      _ = _ := entropy_unitary hps.isHermitian hm huV.1 huV.2
  have h := uniform_block_entropy_loss F hTP A' hA' R hR c hc hb ht
  rwa [hEnt,hEntNext] at h

#print axioms frameProjector_psd
#print axioms frameProjector_trace
#print axioms referenceRotate_forward_comm
#print axioms arbitrary_middle_basis_loss

end ChoiMiddleLossProof
end ForgettingQuantum
