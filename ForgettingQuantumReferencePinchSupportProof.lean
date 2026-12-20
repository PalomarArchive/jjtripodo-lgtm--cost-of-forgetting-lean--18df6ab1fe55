module

public import ForgettingQuantumKrausEffectProof
public import ForgettingQuantumReferencePinchBasicProof
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
meta import Mathlib.Tactic.ByContra

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace ReferencePinchSupportProof
open PlatypusSpectralEffects KrausEffectProof ReferencePinchEntropyProof

def mask {N K : Type*} [DecidableEq N] [DecidableEq K] (k : K) :
    Matrix (N×K) (N×K) ℂ := diagonal (fun a => if a.2 = k then 1 else 0)

theorem mask_hermitian {N K : Type*} [DecidableEq N] [DecidableEq K] (k : K) :
    (mask (N:=N) k)ᴴ = mask k := by
  unfold mask
  rw [diagonal_conjTranspose]
  congr 1
  funext a
  by_cases h : a.2=k <;> simp [h]

theorem masks_sum {N K : Type*} [DecidableEq N] [DecidableEq K] [Fintype K] :
    (∑ k : K, mask (N:=N) k) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [mask, Matrix.sum_apply]
  · simp [mask, Matrix.sum_apply, h, Matrix.one_apply_ne h]

theorem pinch_mask_sum {N K : Type*} [Fintype N] [DecidableEq N]
    [Fintype K] [DecidableEq K] (A : Matrix (N×K) (N×K) ℂ) :
    refPinch A = ∑ k : K, (mask k)ᴴ*A*mask k := by
  ext i j
  simp only [Matrix.sum_apply, mask_hermitian]
  unfold mask refPinch
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.blockDiagonal_apply, blockAt]
  by_cases h : i.2=j.2
  · simp [h, ite_mul, mul_ite]
    exact congrArg (fun x : N×K => A x j) (Prod.ext rfl h.symm)
  · simp only [h, ite_false]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hi : i.2=k
    · have hj : j.2≠k := fun hz => h (hi.trans hz.symm)
      simp [hi,hj]
    · simp [hi]

theorem pinch_psd {N K : Type*} [Fintype N] [DecidableEq N]
    [Fintype K] [DecidableEq K] {A : Matrix (N×K) (N×K) ℂ} (hA : A.PosSemidef) :
    (refPinch A).PosSemidef := by
  rw [pinch_mask_sum]
  exact Matrix.posSemidef_sum _ fun k _ => hA.conjTranspose_mul_mul_same (mask k)

theorem pinch_kernel_le {N K : Type*} [Fintype N] [DecidableEq N]
    [Fintype K] [DecidableEq K] {A : Matrix (N×K) (N×K) ℂ} (hA : A.PosSemidef)
    (v : N×K → ℂ) (h : refPinch A *ᵥ v = 0) : A *ᵥ v = 0 := by
  have hq : (quad (refPinch A) v).re = 0 := by rw [quad_eq_dotProduct,h,dotProduct_zero]; rfl
  rw [pinch_mask_sum,quad_sum,Complex.re_sum] at hq
  simp_rw [quad_kraus] at hq
  have hnn (k : K) :
      0 ≤ star (mask k *ᵥ v) ⬝ᵥ (A *ᵥ (mask k *ᵥ v)) :=
    hA.dotProduct_mulVec_nonneg _
  have hz (k : K) : (quad A (mask k *ᵥ v)).re = 0 := by
    have hn (j : K) : 0 ≤ (quad A (mask j *ᵥ v)).re := by
      rw [quad_eq_dotProduct]
      exact (RCLike.nonneg_iff.mp (hnn j)).1
    refine le_antisymm ?_ (hn k)
    by_contra! hk
    have hpos : 0 < ∑ j, (quad A (mask j *ᵥ v)).re :=
      Finset.sum_pos' (fun j _ => hn j) ⟨k,Finset.mem_univ _,hk⟩
    rw [hq] at hpos
    exact (lt_irrefl (0:ℝ)) hpos
  have hA0 (k : K) : A *ᵥ (mask k *ᵥ v) = 0 := by
    apply hA.dotProduct_mulVec_zero_iff.mp
    apply Complex.ext
    · simpa only [quad_eq_dotProduct, Complex.zero_re] using hz k
    · exact (RCLike.nonneg_iff.mp (hnn k)).2
  have hv : (∑ k : K, mask k *ᵥ v) = v := by
    have hlin := congrArg (fun T : Matrix (N×K) (N×K) ℂ => T *ᵥ v) (masks_sum (N:=N) (K:=K))
    -- Entrywise distribution of matrix multiplication over the mask family.
    rw [Matrix.one_mulVec] at hlin
    ext i
    have hh := congrFun hlin i
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul] at hh
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct]
    rwa [Finset.sum_comm]
  have hlin := map_sum (Matrix.mulVecLin A) (fun k : K => mask k *ᵥ v) Finset.univ
  simpa only [Matrix.mulVecLin_apply,hv,hA0,Finset.sum_const_zero] using hlin

#print axioms pinch_mask_sum
#print axioms pinch_psd
#print axioms pinch_kernel_le

end ReferencePinchSupportProof
end ForgettingQuantum
