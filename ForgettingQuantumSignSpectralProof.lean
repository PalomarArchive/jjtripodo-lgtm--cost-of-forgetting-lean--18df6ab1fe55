module

public import ForgettingQuantumKrausForwardProof
public import PlatypusMatrixLogWeights
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.Linarith
public import ForgettingQuantumSignPartitionProof

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace SignSpectralProof
open PlatypusUnitaryTesting PlatypusMatrixLogWeights
open ChoiStateProof KrausFrenkelProof

noncomputable def exponentialEven (y : ℝ) := (Real.exp y+Real.exp (-y))/2
noncomputable def exponentialOdd (y : ℝ) := (Real.exp y-Real.exp (-y))/2

theorem sign_eigenvector_star_right {N : Type*} [Fintype N] [DecidableEq N]
    {X : Matrix N N ℂ} (hX : X.IsHermitian) :
    (hX.eigenvectorUnitary : Matrix N N ℂ) * (hX.eigenvectorUnitary : Matrix N N ℂ)ᴴ = 1 := by
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
    Unitary.coe_mul_star_self hX.eigenvectorUnitary

theorem sign_eigenvalues {N : Type*} [Fintype N] [DecidableEq N]
    {X : Matrix N N ℂ} (hX : X.IsHermitian) (hX2 : X*X=1) (i : N) :
    hX.eigenvalues i = 1 ∨ hX.eigenvalues i = -1 := by
  let ell := hX.eigenvalues i
  let u : N → ℂ := ⇑(hX.eigenvectorBasis i)
  have hne : u ≠ 0 := by
    intro hh
    apply hX.eigenvectorBasis.toBasis.ne_zero i
    ext j
    exact congrFun hh j
  have hXu : X *ᵥ u = ell • u := hX.mulVec_eigenvectorBasis i
  have h2 : ell • (ell • u) = u := by
    calc
      _ = X *ᵥ (X *ᵥ u) := by rw [hXu,Matrix.mulVec_smul,hXu]
      _ = _ := by rw [Matrix.mulVec_mulVec,hX2,Matrix.one_mulVec]
  have hn : (ell^2-1) • u = 0 := by rw [sub_smul,pow_two,mul_smul,h2,one_smul,sub_self]
  have hell := (smul_eq_zero.mp hn).resolve_right hne
  have hp : (ell-1)*(ell+1)=0 := by nlinarith only [hell]
  rcases mul_eq_zero.mp hp with hp | hp
  · exact Or.inl (sub_eq_zero.mp hp)
  · exact Or.inr (by change ell = -1; linarith only [hp])

theorem expansion_affine {N : Type*} [Fintype N] [DecidableEq N]
    (U : Matrix N N ℂ) (hU : U*Uᴴ=1) (f : N → ℝ) (a b : ℝ) :
    expansion U (fun i => a+b*f i) = (a:ℂ) • (1:Matrix N N ℂ) + (b:ℂ) • expansion U f := by
  have h1 : expansion U (fun _ => (1:ℝ)) = 1 := by
    rw [expansion_eq_conjugate]
    simp only [Complex.ofReal_one,Matrix.diagonal_one,mul_one,hU]
  have he : expansion U (fun i => a+b*f i) =
      (a:ℂ) • expansion U (fun _ => (1:ℝ)) + (b:ℂ) • expansion U f := by
    ext i j
    have ht (k : N) : ((a+b*f k : ℝ):ℂ)*U i k*star (U j k) =
        (a:ℂ)*(U i k*star (U j k))+(b:ℂ)*((f k:ℂ)*U i k*star (U j k)) := by
      push_cast
      ring
    simp only [expansion,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_one,
      one_mul,ht,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [he,h1]

theorem test_signPartition_affine (z y : ℝ) :
    OppositeGibbsProof.signPartition z y = exponentialEven y+exponentialOdd y*z := by
  unfold OppositeGibbsProof.signPartition exponentialEven exponentialOdd
  ring

theorem forward_affine {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K]
    (F : K → Matrix N N ℂ) (hU : forward F (1:Matrix N N ℂ)=1)
    (X : Matrix N N ℂ) (a b : ℝ) :
    forward F ((a:ℂ) • (1:Matrix N N ℂ) + (b:ℂ) • X) =
      (a:ℂ) • (1:Matrix N N ℂ) + (b:ℂ) • forward F X := by
  have hadd (A B : Matrix N N ℂ) : forward F (A+B)=forward F A+forward F B := by
    unfold forward
    simp only [mul_add,add_mul,Finset.sum_add_distrib]
  rw [hadd,forward_smul,forward_smul,hU]

theorem sign_test_forms {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K]
    (F : K → Matrix N N ℂ) (hU : forward F (1:Matrix N N ℂ)=1)
    (X : Matrix N N ℂ) (hX : X.IsHermitian) (hX2 : X*X=1)
    (hQX : (forward F X).IsHermitian) (y : ℝ) :
    let M := expansion hX.eigenvectorUnitary (fun i => Real.exp (y*hX.eigenvalues i))
    M = (exponentialEven y:ℂ) • (1:Matrix N N ℂ) + (exponentialOdd y:ℂ) • X ∧
      forward F M = expansion hQX.eigenvectorUnitary
        (fun i => OppositeGibbsProof.signPartition (hQX.eigenvalues i) y) := by
  let M := expansion hX.eigenvectorUnitary (fun i => Real.exp (y*hX.eigenvalues i))
  have h1 (i : N) : Real.exp (y*hX.eigenvalues i) =
      exponentialEven y+exponentialOdd y*hX.eigenvalues i := by
    rcases sign_eigenvalues hX hX2 i with hi | hi
    · rw [hi,mul_one]
      unfold exponentialEven exponentialOdd
      ring
    · rw [hi,mul_neg,mul_one]
      unfold exponentialEven exponentialOdd
      ring
  have hMX : M = (exponentialEven y:ℂ) • (1:Matrix N N ℂ) + (exponentialOdd y:ℂ) • X := by
    have hv : expansion hX.eigenvectorUnitary hX.eigenvalues = X := spectralMatrix_id hX
    unfold M
    simp_rw [h1]
    rw [expansion_affine _ (sign_eigenvector_star_right hX),hv]
  refine ⟨hMX,?_⟩
  have hv : expansion hQX.eigenvectorUnitary hQX.eigenvalues = forward F X :=
    spectralMatrix_id hQX
  change forward F M = _
  rw [hMX,forward_affine F hU]
  simp_rw [test_signPartition_affine]
  rw [expansion_affine _ (sign_eigenvector_star_right hQX),hv]

#print axioms sign_eigenvalues
#print axioms expansion_affine
#print axioms forward_affine
#print axioms sign_test_forms

end SignSpectralProof
end ForgettingQuantum
