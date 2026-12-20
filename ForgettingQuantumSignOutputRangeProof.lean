module

public import ForgettingQuantumSignSpectralProof
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Linarith

@[expose] public section

open Matrix Set
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace SignOutputRangeProof
open PlatypusUnitaryTesting PlatypusMatrixLogWeights PlatypusSpectralEffects
open SignSpectralProof KrausFrenkelProof KrausEffectProof

theorem expansion_psd {N : Type*} [Fintype N] [DecidableEq N]
    (U : Matrix N N ℂ) (a : N → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (expansion U a).PosSemidef := by
  rw [expansion_eq_conjugate]
  have hd : (Matrix.diagonal (fun i => (a i:ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i => RCLike.nonneg_iff.mpr ⟨ha i,rfl⟩
  exact hd.mul_mul_conjTranspose_same U

theorem forward_hermitian {N K : Type*} [Fintype N] [Fintype K]
    (F : K → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.IsHermitian) :
    (forward F X).IsHermitian := by
  unfold forward
  exact isSelfAdjoint_sum _ fun a _ => Matrix.isHermitian_mul_mul_conjTranspose (F a) hX

theorem output_sign_bounds_psd {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K]
    (F : K → Matrix N N ℂ) (hU : forward F (1:Matrix N N ℂ)=1)
    {X : Matrix N N ℂ} (hX : X.IsHermitian) (hX2 : X*X=1) :
    (1+forward F X).PosSemidef ∧ (1-forward F X).PosSemidef := by
  have hv : expansion hX.eigenvectorUnitary hX.eigenvalues = X := spectralMatrix_id hX
  have hplus : (1+X).PosSemidef := by
    have hh (i : N) : 0 ≤ (1:ℝ)+1*hX.eigenvalues i := by
      rcases sign_eigenvalues hX hX2 i with hi | hi <;> norm_num [hi]
    have h := expansion_psd hX.eigenvectorUnitary (fun i => 1+1*hX.eigenvalues i) hh
    rw [expansion_affine _ (sign_eigenvector_star_right hX),hv,Complex.ofReal_one,one_smul,one_smul] at h
    exact h
  have hminus : (1-X).PosSemidef := by
    have hh (i : N) : 0 ≤ (1:ℝ)+(-1)*hX.eigenvalues i := by
      rcases sign_eigenvalues hX hX2 i with hi | hi <;> norm_num [hi]
    have h := expansion_psd hX.eigenvectorUnitary (fun i => 1+(-1)*hX.eigenvalues i) hh
    rw [expansion_affine _ (sign_eigenvector_star_right hX),hv,Complex.ofReal_one,Complex.ofReal_neg,
      Complex.ofReal_one,one_smul,neg_one_smul,← sub_eq_add_neg] at h
    exact h
  have hP := forward_psd F hplus
  have hM := forward_psd F hminus
  have hfp : forward F (1+X) = 1+forward F X := by
    simpa only [Complex.ofReal_one,one_smul] using forward_affine F hU X 1 1
  have hfm : forward F (1-X) = 1-forward F X := by
    simpa only [Complex.ofReal_one,Complex.ofReal_neg,one_smul,neg_one_smul,← sub_eq_add_neg] using
      forward_affine F hU X 1 (-1)
  rw [hfp] at hP
  rw [hfm] at hM
  exact ⟨hP,hM⟩

theorem eigenvalues_mem_of_order_bounds {N : Type*} [Fintype N] [DecidableEq N]
    {Y : Matrix N N ℂ} (hY : Y.IsHermitian)
    (hp : (1+Y).PosSemidef) (hm : (1-Y).PosSemidef) (i : N) :
    hY.eigenvalues i ∈ Icc (-1:ℝ) 1 := by
  let ell := hY.eigenvalues i
  let u : N → ℂ := ⇑(hY.eigenvectorBasis i)
  have hne : u ≠ 0 := by
    intro hh
    apply hY.eigenvectorBasis.toBasis.ne_zero i
    ext j
    exact congrFun hh j
  have hYu : Y *ᵥ u = ell • u := hY.mulVec_eigenvectorBasis i
  have hpos : 0 < (star u ⬝ᵥ u).re := by
    have hI := (Matrix.PosDef.one : (1:Matrix N N ℂ).PosDef).dotProduct_mulVec_pos hne
    rw [Matrix.one_mulVec] at hI
    exact (RCLike.pos_iff.mp hI).1
  have hl : 0 ≤ (star u ⬝ᵥ ((1 + Y) *ᵥ u)).re :=
    (RCLike.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg u)).1
  have hr : 0 ≤ (star u ⬝ᵥ ((1 - Y) *ᵥ u)).re :=
    (RCLike.nonneg_iff.mp (hm.dotProduct_mulVec_nonneg u)).1
  rw [Matrix.add_mulVec,Matrix.one_mulVec,hYu,dotProduct_add,dotProduct_smul,
    Complex.add_re,Complex.smul_re,smul_eq_mul] at hl
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,hYu,dotProduct_sub,dotProduct_smul,
    Complex.sub_re,Complex.smul_re,smul_eq_mul] at hr
  change (-1:ℝ) ≤ ell ∧ ell ≤ 1
  constructor
  · apply (mul_le_mul_iff_right₀ hpos).mp
    nlinarith only [hl]
  · apply (mul_le_mul_iff_right₀ hpos).mp
    nlinarith only [hr]

#print axioms expansion_psd
#print axioms forward_hermitian
#print axioms output_sign_bounds_psd
#print axioms eigenvalues_mem_of_order_bounds

end SignOutputRangeProof
end ForgettingQuantum
