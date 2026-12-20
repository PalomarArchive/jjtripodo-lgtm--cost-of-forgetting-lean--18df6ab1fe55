module

public import CostOfForgettingDefs

public import ForgettingQuantumKrausReplayProof
public import ForgettingQuantumTwoChargeAssemblyProof
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

@[expose] public section

open Matrix Set
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace ProcessTwoCutProof
open KrausFrenkelProof PhysicalSpectralTestsProof KrausReplayProof ProcessMomentProof
open FirstQuantumAverageProof TwoChargeAssemblyProof
open ScalarPrimitivesProof ScalarComparisonProof OppositeCurvatureProof OppositeEndpointProof
open PlatypusSpectralComposition PlatypusTraceExpVariational ChoiBasisProof ChoiMiddleLossProof


theorem complementary_process_cut {N K : Type*}
    [Fintype N] [DecidableEq N] [Nonempty N] [Fintype K]
    (F : K → Matrix N N ℂ) (hTP : (∑ a, (F a)ᴴ*F a)=1)
    (hU : (∑ a, F a*(F a)ᴴ)=1)
    (X : Matrix N N ℂ) (hX : X.IsHermitian) (hX2 : X*X=1) (hX0 : X.trace=0)
    (m j k : ℕ) (htime : k+j+1=m)
    (hReset : ∀ A : Matrix N N ℂ,
      iterateK (rev F) m A = ((rateCut (N:=N):ℂ)*A.trace) • (1:Matrix N N ℂ))
    {s D : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hD : 0 ≤ D)
    (hDval : D=slopeLog s*s/2-2*binaryShape s) :
    let B := iterateK (rev F) (k+j) X
    let c := rateCut (N:=N)
    let hc : 0 ≤ c := div_nonneg zero_le_one (Nat.cast_nonneg _)
    slopeLog s*(c*(B*B).trace.re)/(2*s^3)-D ≤
      dropAt F hc j+dropAt F hc k := by
  let c := rateCut (N:=N)
  have hcard : (0:ℝ)<(Fintype.card N:ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : 0 < c := div_pos zero_lt_one hcard
  have hcs : (∑ _ : N, c)=1 := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold c rateCut
    field_simp [hcard.ne']
  have hTPr : (∑ a, (rev F a)ᴴ*rev F a)=1 := by
    simpa only [rev,Matrix.conjTranspose_conjTranspose] using hU
  have hUr : (∑ a, rev F a*(rev F a)ᴴ)=1 := by
    simpa only [rev,Matrix.conjTranspose_conjTranspose] using hTP
  have hunital : forward F (1:Matrix N N ℂ)=1 := by simpa only [forward,mul_one] using hU
  have hunitalr : forward (rev F) (1:Matrix N N ℂ)=1 := by
    simpa only [forward,mul_one] using hUr
  let B := iterateK (rev F) (k+j) X
  let T := iterateK F j B
  have hB : B.IsHermitian := iterateK_hermitian (rev F) (k+j) hX
  have hT : T.IsHermitian := iterateK_hermitian F j hB
  have hB0 : B.trace=0 := (iterateK_trace (rev F) hTPr (k+j) X).trans hX0
  have hQB : forward (rev F) B=0 := by
    change iterateK (rev F) (k+j+1) X=0
    rw [htime,hReset,hX0,mul_zero,zero_smul]
  have hResetB : iterateK F m B=0 :=
    adjoint_reset_annihilates_traceless (forwardComplexLinear F) (forwardComplexLinear (rev F))
      (kraus_adjoint_complex F) m (fun A => (c:ℂ)*A.trace) hReset B hB0
  let U : Matrix N N ℂ := ↑hT.eigenvectorUnitary
  have hUl : Uᴴ * U = 1 := star_left hT
  have hUframeR : U * Uᴴ = 1 := star_right hT
  let P := fun i : N => frameUnit U i i
  let ρ := fun i : N => iterateK (rev F) j (P i)
  let σ := fun i : N => iterateK F k (P i)
  let t := hT.eigenvalues
  let x := fun i : N => t i/s^3
  let v := c*(B*B).trace.re
  have hρ (i : N) : (ρ i).PosSemidef := iterateK_psd (rev F) j (frameProjector_psd U i)
  have hσ (i : N) : (σ i).PosSemidef := iterateK_psd F k (frameProjector_psd U i)
  have hρ1 (i : N) : (ρ i).trace.re=1 := by
    change (iterateK (rev F) j (P i)).trace.re=1
    rw [iterateK_trace (rev F) hTPr, frameProjector_trace U hUl]
    rfl
  have hσ1 (i : N) : (σ i).trace.re=1 := by
    change (iterateK F k (P i)).trace.re=1
    rw [iterateK_trace F hTP, frameProjector_trace U hUl]
    rfl
  have hAvg : (∑ i, c • ρ i) = (c:ℂ) • (1:Matrix N N ℂ) :=
    frame_ensemble_average U hUframeR (iterateK (rev F) j)
      (iterateK_unit (rev F) hUr j) c
  have ht (i : N) : (ρ i*B).trace.re=t i := by
    have hh := iterateK_adjoints F j B (P i)
    rw [Matrix.trace_mul_comm (iterateK F j B) (P i),
      Matrix.trace_mul_comm B (iterateK (rev F) j (P i))] at hh
    change (iterateK (rev F) j (P i)*B).trace.re=t i
    rw [← hh]
    exact trace_frame_eigenvalue hT i
  have hSignal : (∑ i, c*x i*(σ i*X).trace.re)=v/s^3 := by
    have hadj : (iterateK F k (iterateK F j B)*X).trace =
        (B*iterateK (rev F) (k+j) X).trace := by
      rw [← replay_add,iterateK_adjoints]
    exact process_opposite_signal (iterateK F j) (iterateK F k) (iterateK (rev F) (k+j))
      B X hT rfl hadj c s
  have hCancel (Γ : Matrix N N ℂ) :
      (∑ i, c*x i*(forward F (σ i)*Γ).trace.re)=0 := by
    have h0 : iterateK F (k+1) (iterateK F j B)=0 := by
      rw [← replay_add,show (k+1)+j=m by omega]
      exact hResetB
    exact process_opposite_cancel (iterateK F j) (iterateK F (k+1))
      B Γ hT h0 c s
  have hFirst := first_quantum_average_charge (rev F) hTPr hunitalr ρ hρ hρ1
    (fun _ => c) (fun _ => hc.le) c hAvg B hB hQB t ht s hs.1 hs.2
  have hFirstM := dropAt_middle (rev F) hTPr U hUl hUframeR hc j
  have hFirstM' :
      (∑ i, c*(matEntropy (forward_psd (rev F) (hρ i)).isHermitian - matEntropy (hρ i).isHermitian)) ≤
        dropAt F hc.le j := by
    rw [dropAt_reverse F hc.le j]
    simpa only [Finset.mul_sum,ρ,P] using hFirstM
  have hOpp := opposite_quantum_average_charge F hTP hunital X hX hX2 σ hσ hσ1
    (fun _ => c) x (fun _ => hc.le) hcs hCancel hs hD hDval hSignal
  have hOppM := dropAt_middle F hTP U hUl hUframeR hc k
  have hOppM' :
      (∑ i, c*(matEntropy (forward_psd F (hσ i)).isHermitian - matEntropy (hσ i).isHermitian)) ≤
        dropAt F hc.le k := by
    simpa only [Finset.mul_sum,σ,P] using hOppM
  have h1 := hFirst.trans hFirstM'
  have h2 := hOpp.trans hOppM'
  have hh : h s 1=slopeLog s := by simp [h,slopeLog]
  have hj : J s=binaryShape s := J_eq_binary_shape hs.1 hs.2
  have hL : L s=binaryShape s+D := by unfold L; rw [hh,hj,hDval]; ring
  change ((∑ i, c*(2*|t i|/s))*(J s/s^2)-(v/s^2)*(h s 1/(2*s))+
    (∑ i, c*((t i)^2/s^2))*(L s/s^4)) ≤ _ at h1
  rw [first_charge_coefficient_alignment (fun _ => c) t s (J s) (h s 1) (L s) v hs.1,hh,hj,hL] at h1
  have hScaled : slopeLog s*(v/s^3)=2*(slopeLog s*v/(2*s^3)) := by ring
  rw [hScaled] at h2
  change slopeLog s*v/(2*s^3)-D ≤ dropAt F hc.le j+dropAt F hc.le k
  dsimp only [x] at h2
  linarith only [h1,h2]

#print axioms complementary_process_cut

end ProcessTwoCutProof
end ForgettingQuantum
