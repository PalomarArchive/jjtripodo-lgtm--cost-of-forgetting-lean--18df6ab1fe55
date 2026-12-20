module

public import ForgettingQuantumProcessTwoCutProof
public import ForgettingQuantumScalarTelescopeCore
public import ForgettingQuantumChoiEndpointsProof
public import Mathlib.Algebra.BigOperators.Intervals
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

@[expose] public section

open Matrix Set
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace ProcessTelescopeProof
open KrausReplayProof ChoiEndpointsProof ProcessTwoCutProof ChoiReverseProof
open PlatypusTraceExpVariational PlatypusInertiaResolvent UniformChoiBlockProof OppositeCurvatureProof
open PhysicalSpectralTestsProof SignOutputRangeProof OppositeEndpointProof
open PlatypusSpectralComposition ChoiMiddleLossProof KrausFrenkelProof

theorem entropyAt_zero {N K : Type*} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype K]
    (F : K → Matrix N N ℂ) :
    entropyAt F (c:=rateCut (N:=N)) (div_nonneg zero_le_one (Nat.cast_nonneg _)) 0=0 := by
  unfold entropyAt
  exact entropy_projection_zero _ _ choi_id_idempotent

theorem entropyAt_reset {N K : Type*} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype K]
    (F : K → Matrix N N ℂ) (m : ℕ)
    (hReset : ∀ A : Matrix N N ℂ,
      iterateK (rev F) m A = ((rateCut (N:=N):ℂ)*A.trace) • (1:Matrix N N ℂ)) :
    entropyAt F (c:=rateCut (N:=N)) (div_nonneg zero_le_one (Nat.cast_nonneg _)) m=
      2*Real.log (Fintype.card N:ℝ) := by
  let c := rateCut (N:=N)
  have hd : (0:ℝ)<(Fintype.card N:ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : 0<c := div_pos zero_lt_one hd
  change entropyAt F hc.le m = _
  rw [entropyAt_reverse F hc.le m]
  have hC : choi c (iterateK (rev F) m) = ((c^2:ℝ):ℂ) •
      (1:Matrix (N×N) (N×N) ℂ) := by
    rw [Complex.ofReal_pow]
    exact choi_reset_scalar c _ hReset
  have hE : entropyAt (rev F) hc.le m =
      matEntropy (smul_hermitian (Matrix.isHermitian_one :
        (1:Matrix (N×N) (N×N) ℂ).IsHermitian) (c^2)) :=
    entropy_congr _ _ hC
  rw [hE, scalar_identity_entropy _ (pow_pos hc _)]
  have hm : (Fintype.card (N×N):ℝ) * c^2=1 := by
    rw [Fintype.card_prod,Nat.cast_mul]
    unfold c rateCut
    field_simp [hd.ne']
  have hlog : Real.log (c^2) = -(2:ℝ)*Real.log (Fintype.card N:ℝ) := by
    rw [Real.log_pow]
    unfold c rateCut
    rw [Real.log_div (by norm_num : (1:ℝ)≠0) hd.ne',Real.log_one]
    norm_num
  rw [hm,hlog]
  ring

theorem process_supporting_tangent_bound {N K : Type*}
    [Fintype N] [DecidableEq N] [Nonempty N] [Fintype K]
    (F : K → Matrix N N ℂ) (hTP : (∑ a, (F a)ᴴ*F a)=1)
    (hU : (∑ a, F a*(F a)ᴴ)=1)
    (X : Matrix N N ℂ) (hX : X.IsHermitian) (hX2 : X*X=1) (hX0 : X.trace=0)
    (m : ℕ)
    (hReset : ∀ A : Matrix N N ℂ,
      iterateK (rev F) m A = ((rateCut (N:=N):ℂ)*A.trace) • (1:Matrix N N ℂ))
    {s D : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hD : 0 ≤ D)
    (hDval : D=slopeLog s*s/2-2*binaryShape s) :
    let B := iterateK (rev F) (m-1) X
    let v := rateCut (N:=N)*(B*B).trace.re
    (m:ℝ)*(slopeLog s*v/(4*s^3)-D/2) ≤ 2*Real.log (Fintype.card N:ℝ) := by
  let B := iterateK (rev F) (m-1) X
  let v := rateCut (N:=N)*(B*B).trace.re
  have hc : 0 ≤ rateCut (N:=N) := div_nonneg zero_le_one (Nat.cast_nonneg _)
  let g := fun j => entropyAt F hc j
  let C := slopeLog s*v/(4*s^3)-D/2
  have hh (j k : ℕ) (ht : k+j+1=m) :
      2*C ≤ (g (j+1)-g j)+(g (k+1)-g k) := by
    have hp := complementary_process_cut F hTP hU X hX hX2 hX0 m j k ht hReset hs hD hDval
    have hj : k+j=m-1 := by omega
    dsimp only at hp
    rw [hj] at hp
    change slopeLog s*v/(2*s^3)-D ≤ _ at hp
    have halfEq : 2*C=slopeLog s*v/(2*s^3)-D := by unfold C; ring
    rw [halfEq]
    exact hp
  have hp := reflected_two_cut_telescope g m C hh
  change (m:ℝ)*C ≤ entropyAt F hc m-entropyAt F hc 0 at hp
  have hm : entropyAt F hc m = 2*Real.log (Fintype.card N:ℝ) := entropyAt_reset F m hReset
  have h₀ : entropyAt F hc 0 = 0 := entropyAt_zero F
  rwa [hm,h₀,sub_zero] at hp

theorem actual_retention_in_unit {N K : Type*}
    [Fintype N] [DecidableEq N] [Nonempty N] [Fintype K]
    (F : K → Matrix N N ℂ) (hU : (∑ a, F a*(F a)ᴴ)=1)
    (X : Matrix N N ℂ) (hX : X.IsHermitian) (hX2 : X*X=1) (n : ℕ) :
    let B := iterateK F n X
    rateCut (N:=N)*(B*B).trace.re ∈ Icc (0:ℝ) 1 := by
  let I : Unit → Matrix N N ℂ := fun _ => 1
  have hI (A : Matrix N N ℂ) : forward I A=A := by simp [forward,I]
  have hpm := output_sign_bounds_psd I (hI 1) hX hX2
  rw [hI X] at hpm
  let B := iterateK F n X
  let c := rateCut (N:=N)
  have hB : B.IsHermitian := iterateK_hermitian F n hX
  have hplus : (1+B).PosSemidef := by
    have h := iterateK_psd F n hpm.1
    rwa [map_add,iterateK_unit F hU] at h
  have hminus : (1-B).PosSemidef := by
    have h := iterateK_psd F n hpm.2
    rwa [map_sub,iterateK_unit F hU] at h
  have he (i : N) := eigenvalues_mem_of_order_bounds hB hplus hminus i
  have htrace : (B*B).trace.re=∑ i, (hB.eigenvalues i)^2 := by
    rw [← frame_sum_second hB,Matrix.trace_sum,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    let U : Matrix N N ℂ := ↑hB.eigenvectorUnitary
    have hUleft : Uᴴ * U = 1 := star_left hB
    rw [Matrix.trace_smul,frameProjector_trace _ hUleft]
    simp only [Complex.real_smul, mul_one, Complex.ofReal_re]
  have hc : 0 ≤ c := div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hcard : (0:ℝ)<(Fintype.card N:ℝ) := by exact_mod_cast Fintype.card_pos
  change c*(B*B).trace.re ∈ Icc (0:ℝ) 1
  rw [htrace]
  constructor
  · exact mul_nonneg hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have hsum : (∑ i, (hB.eigenvalues i)^2) ≤ (Fintype.card N:ℝ) := by
      have hh : (∑ i, (hB.eigenvalues i)^2) ≤ ∑ _ : N, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have hp := mul_nonneg (show 0 ≤ 1+hB.eigenvalues i by linarith only [(he i).1])
          (show 0 ≤ 1-hB.eigenvalues i by linarith only [(he i).2])
        nlinarith only [hp]
      simpa using hh
    have hh := mul_le_mul_of_nonneg_left hsum hc
    have h1 : c*(Fintype.card N:ℝ)=1 := by unfold c rateCut; field_simp [hcard.ne']
    exact hh.trans_eq h1

#print axioms reflected_two_cut_telescope
#print axioms entropyAt_zero
#print axioms entropyAt_reset
#print axioms process_supporting_tangent_bound
#print axioms actual_retention_in_unit

end ProcessTelescopeProof
end ForgettingQuantum
