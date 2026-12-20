module

public import PlatypusUnitaryEntropy
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section
open Matrix
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace FrameQuantumTestProof
open PlatypusUnitaryTesting PlatypusMatrixLogWeights
open PlatypusDiagonalFunctional PlatypusUnitaryEntropy

theorem expansion_posDef {N : Type*} [Fintype N] [DecidableEq N]
    (U : Matrix N N ℂ) (hu : U*Uᴴ=1) (a : N → ℝ) (ha : ∀ i, 0 < a i) :
    (expansion U a).PosDef := by
  rw [expansion_eq_conjugate]
  have hd : (Matrix.diagonal (fun i => (a i:ℂ))).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i => RCLike.pos_iff.mpr ⟨ha i,rfl⟩
  have hUi : Function.Injective (Uᴴ).mulVec := by
    intro x y he
    have hh := congrArg (fun v : N → ℂ => U *ᵥ v) he
    simpa only [Matrix.mulVec_mulVec,hu,Matrix.one_mulVec] using hh
  simpa only [Matrix.conjTranspose_conjTranspose] using hd.conjTranspose_mul_mul_same hUi

theorem expansion_log {N : Type*} [Fintype N] [DecidableEq N]
    (U : Matrix N N ℂ) (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    (a : N → ℝ) (h : (expansion U a).IsHermitian) :
    spectralMatrix h Real.log = expansion U (fun i => Real.log (a i)) := by
  rw [expansion_eq_conjugate U (fun i => Real.log (a i))]
  exact spectral_of_form h a Real.log (expansion_eq_conjugate U a) hu hu'

#print axioms expansion_posDef
#print axioms expansion_log

end FrameQuantumTestProof
end ForgettingQuantum
