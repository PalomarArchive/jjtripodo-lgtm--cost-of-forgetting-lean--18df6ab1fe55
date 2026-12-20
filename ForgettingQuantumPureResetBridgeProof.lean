module

public import ForgettingQuantumKrausReplayProof
meta import Mathlib.Tactic.LinearCombination
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.NormNum

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace PureResetBridgeProof
open KrausReplayProof

def pureProbe {N : Type*} (u : N → ℂ) : Matrix N N ℂ := vecMulVec u (star u)

theorem pureProbe_polarization {N : Type*} (u v : N → ℂ) :
    pureProbe (u+v)-pureProbe (u-v) +
      Complex.I • (pureProbe (u+Complex.I • v)-pureProbe (u-Complex.I • v)) =
        (4:ℂ) • vecMulVec u (star v) := by
  ext i j
  simp only [pureProbe,Matrix.vecMulVec_apply,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.star_apply,
    star_add,star_sub,star_mul,Complex.star_def,Complex.conj_I]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem vecMulVec_single_one {N : Type*} [DecidableEq N] (i j : N) :
    vecMulVec (Pi.single i (1:ℂ)) (star (Pi.single j (1:ℂ))) = Matrix.single i j 1 := by
  ext x y
  by_cases h₁ : x=i <;> by_cases h₂ : y=j
  · simp_all [Matrix.vecMulVec_apply, Matrix.single]
  · have h₂' := Ne.symm h₂
    simp_all [Matrix.vecMulVec_apply, Matrix.single]
  · have h₁' := Ne.symm h₁
    simp_all [Matrix.vecMulVec_apply, Matrix.single]
  · have h₁' := Ne.symm h₁
    have h₂' := Ne.symm h₂
    simp_all [Matrix.vecMulVec_apply, Matrix.single]

theorem span_pure_probe_vanishing {N V : Type*} [Fintype N] [DecidableEq N]
    [AddCommGroup V] [Module ℂ V] (L : Matrix N N ℂ →ₗ[ℂ] V)
    (h : ∀ u : N → ℂ, L (pureProbe u)=0) : ∀ A, L A=0 := by
  have houter (u v : N → ℂ) : L (vecMulVec u (star v))=0 := by
    have hh := congrArg L (pureProbe_polarization u v)
    simp only [map_add,map_sub,map_smul,h,sub_self,smul_zero,add_zero] at hh
    exact (smul_eq_zero.mp hh.symm).resolve_left (by norm_num)
  have hsingle (i j : N) : L (Matrix.single i j 1)=0 := by
    rw [← vecMulVec_single_one]
    exact houter _ _
  intro A
  have hA : A = ∑ i, ∑ j, A i j • Matrix.single i j 1 := by
    ext i j
    simp [Matrix.sum_apply,Matrix.single,ite_and,eq_comm,mul_ite]
  rw [hA]
  simp only [map_sum,map_smul,hsingle,smul_zero,Finset.sum_const_zero]

def traceResetLinear {N : Type*} [Fintype N] [DecidableEq N]
    (c : ℂ) : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ where
  toFun A := (c*A.trace) • (1:Matrix N N ℂ)
  map_add' A B := by simp [Matrix.trace_add,mul_add,add_smul]
  map_smul' r A := by
    simp only [Matrix.trace_smul,smul_eq_mul,← mul_smul,RingHom.id_apply]
    congr 1
    ring

theorem pure_reset_extends {N : Type*} [Fintype N] [DecidableEq N]
    (L : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) (c : ℂ)
    (h : ∀ u : N → ℂ, L (pureProbe u)=(c*(pureProbe u).trace) • (1:Matrix N N ℂ)) :
    ∀ A, L A=(c*A.trace) • (1:Matrix N N ℂ) := by
  have hv (u : N → ℂ) : (L - traceResetLinear c : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) (pureProbe u)=0 := by
    change L (pureProbe u)-(c*(pureProbe u).trace) • (1:Matrix N N ℂ)=0
    rw [h,sub_self]
  intro A
  have hA := span_pure_probe_vanishing (L - traceResetLinear c : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) hv A
  exact sub_eq_zero.mp hA

theorem adjoint_full_reset_iff {N : Type*} [Fintype N] [DecidableEq N]
    (L Q : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) (c : ℂ)
    (hAdj : ∀ A B : Matrix N N ℂ, (L A*B).trace=(A*Q B).trace) :
    (∀ A, L A=(c*A.trace) • (1:Matrix N N ℂ)) ↔
      (∀ B, Q B=(c*B.trace) • (1:Matrix N N ℂ)) := by
  have go (L Q : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ)
      (hAdj : ∀ A B : Matrix N N ℂ, (L A*B).trace=(A*Q B).trace)
      (hL : ∀ A, L A=(c*A.trace) • (1:Matrix N N ℂ)) :
      ∀ B, Q B=(c*B.trace) • (1:Matrix N N ℂ) := by
    intro B
    apply trace_mul_right_separates
    intro A
    rw [Matrix.trace_mul_comm (Q B) A,← hAdj,hL,Matrix.smul_mul,Matrix.smul_mul,
      one_mul,one_mul,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]
    ring
  constructor
  · exact go L Q hAdj
  · apply go Q L
    intro A B
    rw [Matrix.trace_mul_comm (Q A) B, Matrix.trace_mul_comm A (L B)]
    exact (hAdj B A).symm

theorem pure_forward_reset_produces_observable_reset {N K : Type*}
    [Fintype N] [DecidableEq N] [Fintype K]
    (F : K → Matrix N N ℂ) (m : ℕ) (c : ℂ)
    (h : ∀ u : N → ℂ,
      iterateK F m (pureProbe u)=(c*(pureProbe u).trace) • (1:Matrix N N ℂ)) :
    ∀ A, iterateK (rev F) m A=(c*A.trace) • (1:Matrix N N ℂ) :=
  (adjoint_full_reset_iff (iterateK F m) (iterateK (rev F) m) c
    (iterateK_adjoints F m)).mp (pure_reset_extends (iterateK F m) c h)

#print axioms pureProbe_polarization
#print axioms span_pure_probe_vanishing
#print axioms pure_reset_extends
#print axioms adjoint_full_reset_iff
#print axioms pure_forward_reset_produces_observable_reset

end PureResetBridgeProof
end ForgettingQuantum
