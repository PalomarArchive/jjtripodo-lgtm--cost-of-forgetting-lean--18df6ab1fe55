module

public import ForgettingQuantumSignOutputRangeProof
public import ForgettingQuantumFrameSpectralCoreProof
public import ForgettingQuantumPositiveComparatorProof

meta import Mathlib.Tactic.Linarith

@[expose] public section

open Matrix Set
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace OppositeOperatorChargeProof
open PlatypusUnitaryTesting PlatypusMatrixLogWeights PlatypusSpectralComposition PlatypusUnitaryEntropy
open PlatypusSpectralEffects PlatypusTraceExpVariational
open OppositeGibbsProof
open SignSpectralProof SignOutputRangeProof FrameQuantumTestProof QuantumTestLossProof KrausFrenkelProof

theorem trace_eigenframe_expansion {N : Type*} [Fintype N] [DecidableEq N]
    (ρ : Matrix N N ℂ) {Y : Matrix N N ℂ} (hY : Y.IsHermitian) (a : N → ℝ) :
    (ρ*expansion hY.eigenvectorUnitary a).trace.re =
      ∑ i, a i*spectralWeight ρ hY i := by
  rw [Matrix.trace_mul_comm, ← pairing_trace]
  exact projector_pairing a (Col hY.eigenvectorUnitary) ρ

theorem weights_sum_one {N : Type*} [Fintype N] [DecidableEq N]
    {ρ Y : Matrix N N ℂ} (hρ : ρ.trace.re=1) (hY : Y.IsHermitian) :
    (∑ i, spectralWeight ρ hY i)=1 := by
  have hh := trace_spectralMatrix ρ hY (fun _ => (1:ℝ))
  simpa only [spectralMatrix_const,Complex.ofReal_one,one_smul,mul_one,one_mul,hρ] using hh.symm

private theorem log_expansion_exp_scaled {N : Type*} [Fintype N] [DecidableEq N]
    {X : Matrix N N ℂ} (hX : X.IsHermitian) (y : ℝ)
    (hM : (expansion hX.eigenvectorUnitary
      (fun i => Real.exp (y*hX.eigenvalues i))).IsHermitian) :
    spectralMatrix hM Real.log = (y : ℂ) • X := by
  let U : Matrix N N ℂ := ↑hX.eigenvectorUnitary
  have hU₁ : Uᴴ * U = 1 := star_left hX
  have hU₂ : U * Uᴴ = 1 := star_right hX
  calc
    spectralMatrix hM Real.log =
      expansion hX.eigenvectorUnitary (fun i => Real.log (Real.exp (y*hX.eigenvalues i))) :=
        @expansion_log N _ _ U hU₁ hU₂ (fun i => Real.exp (y*hX.eigenvalues i)) hM
    _ = expansion hX.eigenvectorUnitary (fun i => y*hX.eigenvalues i) := by
      simp only [Real.log_exp]
    _ = (y : ℂ) • X := by
      have hX' : expansion hX.eigenvectorUnitary hX.eigenvalues = X := spectralMatrix_id hX
      have he := expansion_affine hX.eigenvectorUnitary (star_right hX) hX.eigenvalues 0 y
      simpa only [zero_add, Complex.ofReal_zero, zero_smul, hX'] using he

private theorem transported_expansion_log {N : Type*} [Fintype N] [DecidableEq N]
    {A : Matrix N N ℂ} (hA : A.IsHermitian) (U : Matrix N N ℂ)
    (hu : Uᴴ * U = 1) (hu' : U * Uᴴ = 1) (a : N → ℝ)
    (ha : A = expansion U a) :
    spectralMatrix hA Real.log = expansion U (fun i => Real.log (a i)) := by
  have hE : (expansion U a).IsHermitian := by
    rw [← ha]
    exact hA
  have he : (⟨A, hA⟩ : {Z : Matrix N N ℂ // Z.IsHermitian}) =
      ⟨expansion U a, hE⟩ := Subtype.ext ha
  have ht := congrArg (fun p : {Z : Matrix N N ℂ // Z.IsHermitian} =>
    spectralMatrix p.2 Real.log) he
  exact ht.trans (expansion_log U hu hu' a hE)

theorem opposite_operator_of_weighted_majorant {N K : Type*}
    [Fintype N] [DecidableEq N] [Fintype K]
    (F : K → Matrix N N ℂ) (hTP : (∑ a, (F a)ᴴ*F a)=1)
    (hU : forward F (1:Matrix N N ℂ)=1)
    (X : Matrix N N ℂ) (hX : X.IsHermitian) (hX2 : X*X=1)
    (slope : ℝ) (base : ℝ → ℝ)
    (hMajorant : ∀ (z : N → ℝ), (∀ i, z i ∈ Icc (-1:ℝ) 1) →
      ∃ γ : N → ℝ, ∀ (w : N → ℝ) (x : ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i)=1 →
        (∑ i, w i*Real.log (signPartition (z i) (slope*x))) ≤
          base x+x*(∑ i, w i*γ i)) :
    ∃ Γ : Matrix N N ℂ, ∀ (ρ : Matrix N N ℂ) (hρ : ρ.PosSemidef),
      ρ.trace.re=1 → ∀ x : ℝ,
      (slope*x)*(ρ*X).trace.re -
        (base x+
          x*(forward F ρ*Γ).trace.re) ≤
        matEntropy (forward_psd F hρ).isHermitian-matEntropy hρ.isHermitian := by
  let Y := forward F X
  have hY : Y.IsHermitian := forward_hermitian F hX
  have hpm := output_sign_bounds_psd F hU hX hX2
  let z := hY.eigenvalues
  have hz (i : N) : z i ∈ Icc (-1:ℝ) 1 :=
    eigenvalues_mem_of_order_bounds hY hpm.1 hpm.2 i
  obtain ⟨γ,hγ⟩ := hMajorant z hz
  let Γ := expansion hY.eigenvectorUnitary γ
  refine ⟨Γ,fun ρ hρ hρ1 x => ?_⟩
  let y := slope*x
  let M := expansion hX.eigenvectorUnitary (fun i => Real.exp (y*hX.eigenvalues i))
  have hM : M.PosDef := expansion_posDef hX.eigenvectorUnitary (star_right hX)
    (fun i => Real.exp (y*hX.eigenvalues i)) (fun i => Real.exp_pos _)
  have hlogM : spectralMatrix hM.isHermitian Real.log = (y : ℂ) • X :=
    log_expansion_exp_scaled hX y hM.isHermitian
  have hform : forward F M =
      expansion hY.eigenvectorUnitary (fun i => signPartition (z i) y) :=
    (sign_test_forms F hU X hX hX2 hY y).2
  have hQlog :=
    transported_expansion_log (forward_psd F hM.posSemidef).isHermitian
      hY.eigenvectorUnitary (star_left hY) (star_right hY)
      (fun i => signPartition (z i) y) hform
  have hρt : (forward F ρ).trace.re=1 := (forward_trace F hTP ρ).trans hρ1
  let w := spectralWeight (forward F ρ) hY
  have hw (i : N) : 0 ≤ w i := spectralWeight_nonneg (forward_psd F hρ) hY i
  have hm : (∑ i, w i)=1 := weights_sum_one hρt hY
  have hW := hγ w x hw hm
  have hΓ : (forward F ρ*Γ).trace.re = ∑ i, w i*γ i := by
    simpa only [Γ,w,mul_comm] using trace_eigenframe_expansion (forward F ρ) hY γ
  have hQbound : (forward F ρ*spectralMatrix (forward_psd F hM.posSemidef).isHermitian Real.log).trace.re ≤
      base x+x*(forward F ρ*Γ).trace.re := by
    rw [hQlog,trace_eigenframe_expansion,hΓ]
    simpa only [mul_comm,y,w] using hW
  have hRaw := positive_comparator_loss F hTP hρ hM
  rw [hlogM,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul] at hRaw
  change y*(ρ*X).trace.re - _ ≤ _
  linarith only [hRaw,hQbound]


#print axioms trace_eigenframe_expansion
#print axioms weights_sum_one
#print axioms opposite_operator_of_weighted_majorant

end OppositeOperatorChargeProof
end ForgettingQuantum
