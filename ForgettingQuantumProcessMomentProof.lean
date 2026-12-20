module

public import ForgettingQuantumFrameMomentCoreProof
public import ForgettingQuantumSpectralMomentProof
meta import Mathlib.Tactic.Ring

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace ProcessMomentProof
open ChoiBasisProof PhysicalSpectralTestsProof SpectralMomentProof
open PlatypusMatrixLogWeights PlatypusUnitaryTesting

theorem trace_frame_eigenvalue {N : Type*} [Fintype N] [DecidableEq N]
    {T : Matrix N N ℂ} (hT : T.IsHermitian) (i : N) :
    (frameUnit hT.eigenvectorUnitary i i*T).trace.re = hT.eigenvalues i := by
  let a := fun j : N => if j=i then (1:ℝ) else 0
  have he : expansion hT.eigenvectorUnitary a = frameUnit hT.eigenvectorUnitary i i := by
    rw [expansion_sum_frame_real]
    simp [a,ite_smul]
  rw [Matrix.trace_mul_comm, ← he]
  have htrace : (T * expansion hT.eigenvectorUnitary a).trace.re =
      ∑ j, a j * spectralWeight T hT j := by
    rw [Matrix.trace_mul_comm, ← pairing_trace]
    exact PlatypusSpectralEffects.projector_pairing a (Col hT.eigenvectorUnitary) T
  rw [htrace]
  simp [a, spectralWeight_self_eq]

theorem frame_ensemble_average {N : Type*} [Fintype N] [DecidableEq N]
    (U : Matrix N N ℂ) (hu : U*Uᴴ=1)
    (L : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ)
    (hL : L (1:Matrix N N ℂ)=1) (c : ℝ) :
    (∑ i, c • L (frameUnit U i i)) = (c:ℂ) • (1:Matrix N N ℂ) := by
  have hl := map_sum (L.restrictScalars ℝ) (fun i => c • frameUnit U i i) Finset.univ
  have he : (∑ i, c • frameUnit U i i) = c • (1:Matrix N N ℂ) := by
    rw [← Finset.smul_sum,frame_sum_one U hu]
  change L (∑ i, c • frameUnit U i i) = _ at hl
  rw [he] at hl
  change L ((c:ℂ) • (1:Matrix N N ℂ)) = _ at hl
  rw [map_smul,hL] at hl
  simpa only [LinearMap.restrictScalars_apply,map_smul] using hl.symm

theorem weighted_frame_signal {N : Type*} [Fintype N] [DecidableEq N]
    {T : Matrix N N ℂ} (hT : T.IsHermitian)
    (L : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) (X : Matrix N N ℂ) (c s : ℝ) :
    (∑ i, c*(hT.eigenvalues i/s^3)*(L (frameUnit hT.eigenvectorUnitary i i)*X).trace.re) =
      (c/s^3)*(L T*X).trace.re := by
  have hframe := frame_sum_first hT
  let LR := L.restrictScalars ℝ
  have hsum : (∑ i, hT.eigenvalues i • L (frameUnit hT.eigenvectorUnitary i i)) = L T := by
    have hh := map_sum LR (fun i => hT.eigenvalues i • frameUnit hT.eigenvectorUnitary i i) Finset.univ
    rw [hframe] at hh
    simpa only [LR,map_smul,LinearMap.restrictScalars_apply] using hh.symm
  have he (i : N) :
      c*(hT.eigenvalues i/s^3)*(L (frameUnit hT.eigenvectorUnitary i i)*X).trace.re =
        (c/s^3)*(hT.eigenvalues i*(L (frameUnit hT.eigenvectorUnitary i i)*X).trace.re) := by ring
  simp_rw [he,← Finset.mul_sum]
  congr 1
  have hp := weighted_state_sum Finset.univ realTracePair
    (fun i => L (frameUnit hT.eigenvectorUnitary i i)) X hT.eigenvalues
  rw [hsum] at hp
  exact hp

theorem process_first_mean {N : Type*} [Fintype N] [DecidableEq N]
    (Q Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ)
    (hadj : ∀ A B : Matrix N N ℂ, (Q A*B).trace=(A*Φ B).trace)
    (B : Matrix N N ℂ) (hT : (Φ B).IsHermitian) (i : N) :
    (Q (frameUnit hT.eigenvectorUnitary i i)*B).trace.re = hT.eigenvalues i := by
  rw [hadj]
  exact trace_frame_eigenvalue hT i

theorem process_opposite_signal {N : Type*} [Fintype N] [DecidableEq N]
    (Φj Φk Qjk : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ)
    (B X : Matrix N N ℂ) (hT : (Φj B).IsHermitian)
    (hB : Qjk X=B)
    (hAdj : (Φk (Φj B)*X).trace = (B*Qjk X).trace)
    (c s : ℝ) :
    (∑ i, c*(hT.eigenvalues i/s^3)*(Φk (frameUnit hT.eigenvectorUnitary i i)*X).trace.re) =
      (c*(B*B).trace.re)/s^3 := by
  rw [weighted_frame_signal hT, hAdj,hB]
  ring

theorem process_opposite_cancel {N : Type*} [Fintype N] [DecidableEq N]
    (Φj Φnext : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ)
    (B Γ : Matrix N N ℂ) (hT : (Φj B).IsHermitian)
    (hReset : Φnext (Φj B)=0) (c s : ℝ) :
    (∑ i, c*(hT.eigenvalues i/s^3)*(Φnext (frameUnit hT.eigenvectorUnitary i i)*Γ).trace.re)=0 := by
  rw [weighted_frame_signal hT,hReset,zero_mul,Matrix.trace_zero]
  simp

#print axioms trace_frame_eigenvalue
#print axioms frame_ensemble_average
#print axioms weighted_frame_signal
#print axioms process_first_mean
#print axioms process_opposite_signal
#print axioms process_opposite_cancel

end ProcessMomentProof
end ForgettingQuantum
