module

public import PlatypusBlockEntropy
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Ring

@[expose] public section
open Matrix
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace ChoiEndpointsProof
open PlatypusTraceExpVariational PlatypusMatrixLogWeights
open PlatypusBlockEntropy PlatypusInertiaResolvent

theorem entropy_projection_zero {N : Type*} [Fintype N] [DecidableEq N]
    (P : Matrix N N ℂ) (hP : P.IsHermitian) (hPP : P*P=P) :
    matEntropy hP = 0 := by
  have he (i : N) : hP.eigenvalues i = 0 ∨ hP.eigenvalues i = 1 := by
    let ell := hP.eigenvalues i
    let v : N → ℂ := ⇑(hP.eigenvectorBasis i)
    have hv : v ≠ 0 := by
      intro hz
      apply hP.eigenvectorBasis.toBasis.ne_zero i
      ext j
      exact congrFun hz j
    have h1 : P *ᵥ v = ell • v := hP.mulVec_eigenvectorBasis i
    have h2 : ell • (ell • v) = ell • v := by
      calc
        _ = P *ᵥ (P *ᵥ v) := by rw [h1,Matrix.mulVec_smul,h1]
        _ = _ := by rw [Matrix.mulVec_mulVec,hPP,h1]
    have hz : (ell^2-ell) • v = 0 := by rw [sub_smul,pow_two,mul_smul,h2,sub_self]
    have hl := (smul_eq_zero.mp hz).resolve_right hv
    have hprod : ell*(ell-1)=0 := by nlinarith only [hl]
    rcases mul_eq_zero.mp hprod with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h0)
  unfold matEntropy
  rw [trace_spectralMatrix]
  simp only [spectralWeight_self_eq]
  have hz (i : N) : Real.log (hP.eigenvalues i) * hP.eigenvalues i = 0 := by
    rcases he i with h | h <;> simp [h]
  simp [hz]

theorem scalar_identity_entropy {N : Type*} [Fintype N] [DecidableEq N]
    (c : ℝ) (hc : 0 < c) :
    matEntropy (smul_hermitian (Matrix.isHermitian_one : (1:Matrix N N ℂ).IsHermitian) c) =
      -((Fintype.card N : ℝ)*c*Real.log c) := by
  rw [entropy_scale (Matrix.isHermitian_one : (1:Matrix N N ℂ).IsHermitian) hc]
  rw [entropy_projection_zero _ _ (one_mul _)]
  simp only [Matrix.trace_one,Complex.natCast_re,mul_zero,zero_sub]
  ring

#print axioms entropy_projection_zero
#print axioms scalar_identity_entropy

end ChoiEndpointsProof
end ForgettingQuantum
