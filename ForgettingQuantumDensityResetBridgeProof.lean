module

public import ForgettingQuantumPureResetBridgeProof
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder

namespace ForgettingQuantum
namespace DensityResetBridgeProof
open PureResetBridgeProof KrausReplayProof

theorem density_reset_scales_psd {N : Type*} [Fintype N] [DecidableEq N]
    (L : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) (c : ℂ)
    (h : ∀ A : Matrix N N ℂ, A.PosSemidef → A.trace.re=1 →
      L A=c • (1:Matrix N N ℂ)) {A : Matrix N N ℂ} (hA : A.PosSemidef) :
    L A=(c*A.trace) • (1:Matrix N N ℂ) := by
  by_cases h0 : A=0
  · simp [h0]
  let d := A.trace.re
  have hT := RCLike.nonneg_iff.mp hA.trace_nonneg
  have hdTr : (d:ℂ)=A.trace := by
    apply Complex.ext
    · exact Complex.ofReal_re d
    · simpa only [Complex.ofReal_im,RCLike.im_eq_complex_im] using hT.2.symm
  have hd : 0<d := by
    refine lt_of_le_of_ne hT.1 ?_
    intro hzero
    have ht : A.trace=0 := by rw [← hdTr,← hzero,Complex.ofReal_zero]
    exact h0 (hA.trace_eq_zero_iff.mp ht)
  let ρ := d⁻¹ • A
  have hρ : ρ.PosSemidef := hA.smul (inv_nonneg.mpr hd.le)
  have hρ1 : ρ.trace.re=1 := by
    change (((d⁻¹:ℝ):ℂ) • A).trace.re=1
    rw [Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
    exact inv_mul_cancel₀ hd.ne'
  have hh := h ρ hρ hρ1
  change L (((d⁻¹:ℝ):ℂ) • A)=c • (1:Matrix N N ℂ) at hh
  rw [map_smul] at hh
  have hscaled := congrArg (fun T : Matrix N N ℂ => (d:ℂ) • T) hh
  rw [smul_smul,smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ hd.ne',Complex.ofReal_one,
    one_smul,hdTr,mul_comm A.trace c] at hscaled
  exact hscaled

theorem density_reset_produces_observable_reset {N K : Type*}
    [Fintype N] [DecidableEq N] [Fintype K]
    (F : K → Matrix N N ℂ) (m : ℕ) (c : ℂ)
    (h : ∀ A : Matrix N N ℂ, A.PosSemidef → A.trace.re=1 →
      iterateK F m A=c • (1:Matrix N N ℂ)) :
    ∀ A, iterateK (rev F) m A=(c*A.trace) • (1:Matrix N N ℂ) := by
  apply pure_forward_reset_produces_observable_reset F m c
  intro u
  exact density_reset_scales_psd (iterateK F m) c h (Matrix.posSemidef_vecMulVec_self_star u)

#print axioms density_reset_scales_psd
#print axioms density_reset_produces_observable_reset

end DensityResetBridgeProof
end ForgettingQuantum
