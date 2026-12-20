module

public import ForgettingQuantumChoiStateProof
public import ForgettingQuantumEndpointEntropyCoreProof
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.NormNum

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace ChoiEndpointsProof
open ChoiReverseProof ChoiStateProof PlatypusTraceExpVariational PlatypusMatrixLogWeights
open PlatypusBlockEntropy PlatypusInertiaResolvent

theorem bellVector_norm {N : Type*} [Fintype N] [DecidableEq N]
    (c : ℝ) (hc : 0 ≤ c) :
    star (bellVector c : N×N → ℂ) ⬝ᵥ bellVector c = (Fintype.card N : ℂ)*(c:ℂ) := by
  rw [dotProduct,Fintype.sum_prod_type]
  have hi (i j : N) :
      star (bellVector c (i,j))*bellVector c (i,j) = if j=i then (c:ℂ) else 0 := by
    by_cases h : j=i
    · subst j
      simp [bellVector,← Complex.ofReal_mul,Real.mul_self_sqrt hc]
    · simp [bellVector,Ne.symm h,h]
  simp only [Pi.star_apply,hi]
  simp

theorem choi_id_idempotent {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N] :
    let c := (1:ℝ)/(Fintype.card N : ℝ)
    let P := choi c (id : Matrix N N ℂ → Matrix N N ℂ)
    P*P=P := by
  let c : ℝ := 1/(Fintype.card N : ℝ)
  have hd : (0:ℝ) < (Fintype.card N : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : 0 ≤ c := div_nonneg zero_le_one hd.le
  change choi c id * choi c id = choi c id
  rw [choi_id_rank_one hc,vecMulVec_mul_vecMulVec,bellVector_norm c hc]
  have hcancel : (Fintype.card N : ℂ)*(c:ℂ) = 1 := by
    have hr : (Fintype.card N : ℝ)*c = 1 := by unfold c; field_simp [hd.ne']
    exact_mod_cast hr
  rw [hcancel,one_smul]

theorem choi_reset_scalar {N : Type*} [Fintype N] [DecidableEq N]
    (c : ℝ) (Q : Matrix N N ℂ → Matrix N N ℂ)
    (hQ : ∀ A, Q A = ((c:ℂ)*A.trace) • (1 : Matrix N N ℂ)) :
    choi c Q = ((c:ℂ)^2) • (1 : Matrix (N×N) (N×N) ℂ) := by
  ext i j
  have ht : (Matrix.single i.2 j.2 (1:ℂ)).trace = if i.2=j.2 then 1 else 0 := by
    simp [Matrix.trace,Matrix.diag,Matrix.single,ite_and,eq_comm]
  change (c:ℂ)*Q (Matrix.single i.2 j.2 1) i.1 j.1 = _
  rw [hQ,ht]
  by_cases ha : i.1=j.1 <;> by_cases hb : i.2=j.2 <;>
    simp [Matrix.one_apply,ha,hb,Prod.ext_iff,pow_two]

#print axioms bellVector_norm
#print axioms choi_id_idempotent
#print axioms choi_reset_scalar

end ChoiEndpointsProof
end ForgettingQuantum
