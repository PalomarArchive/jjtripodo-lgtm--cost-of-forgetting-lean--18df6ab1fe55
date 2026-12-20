module

public import ForgettingQuantumProcessTelescopeProof
public import ForgettingClassicalEnvelopeExplicit
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.ByContra

@[expose] public section

open Set Filter
open scoped Topology BigOperators Matrix ComplexOrder

namespace ForgettingQuantum
namespace QuantumEnvelopeConverseProof
open KrausReplayProof ProcessTwoCutProof ProcessTelescopeProof OppositeCurvatureProof
open OppositeEndpointProof ForgettingClassicalEnvelopeRoot ForgettingClassicalEnvelopeCurvature
open ForgettingClassicalEnvelopeExplicit

noncomputable def tiltD (s : ℝ) := slopeLog s*s/2-2*binaryShape s

theorem tiltD_eq_classical (s : ℝ) : tiltD s = H s/2 := by
  unfold tiltD H
  change slopeLog s*s/2-2*binaryShape s=(s*slopeLog s-4*binaryShape s)/2
  ring

theorem tangent_at_matching {s : ℝ} (_hs : 0<s) :
    slopeLog s*s^4/(4*s^3)-tiltD s/2=binaryShape s := by
  unfold tiltD
  field_simp [_hs.ne']; ring

theorem tangent_at_root {θ v : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) (hr : H θ=0) :
    slopeLog θ*v/(4*θ^3)-tiltD θ/2=secantL θ*v := by
  have hz : tiltD θ=0 := by rw [tiltD_eq_classical,hr,zero_div]
  have h := tangent_at_matching hθ.1
  rw [hz,zero_div,sub_zero] at h
  rw [hz,zero_div,sub_zero]
  change slopeLog θ*v/(4*θ^3)=binaryShape θ/θ^4*v
  rw [← h]
  field_simp [hθ.1.ne']

theorem envelope_value_low {θ v : ℝ} (hv : v≤θ^4) :
    envelopeCandidate (θ^4) (secantL θ) L v=secantL θ*v := by
  simp [envelopeCandidate,flatExtend,hv]

theorem envelope_value_high {θ v : ℝ} (hv : θ^4<v) :
    envelopeCandidate (θ^4) (secantL θ) L v=L v := by
  simp only [envelopeCandidate,flatExtend,not_le.mpr hv,ite_false]
  ring

/-- Finite tracial converse for an actual finite bistochastic Kraus channel.
No CMI/SSA premise. Reset is an equality of the repeated observable map
on all matrices, including its exact normalized trace. -/
theorem quantum_tracial_full_reset_bound {N K : Type*}
    [Fintype N] [DecidableEq N] [Nonempty N] [Fintype K]
    (F : K → Matrix N N ℂ) (hTP : (∑ a, (F a)ᴴ*F a)=1)
    (hU : (∑ a, F a*(F a)ᴴ)=1)
    (X : Matrix N N ℂ) (hX : X.IsHermitian) (hX2 : X*X=1) (hX0 : X.trace=0)
    (m : ℕ)
    (hReset : ∀ A : Matrix N N ℂ,
      iterateK (rev F) m A = ((rateCut (N:=N):ℂ)*A.trace) • (1:Matrix N N ℂ)) :
    ∃ θ∈Ioo (0:ℝ) 1, H θ=0 ∧
      let B := iterateK (rev F) (m-1) X
      let v := rateCut (N:=N)*(B*B).trace.re
      let C := envelopeCandidate (θ^4) (secantL θ) L
      (m:ℝ)*C v ≤ 2*Real.log (Fintype.card N:ℝ) := by
  obtain ⟨θ,hθ',hroot,_hneg,hpos,_hder⟩ := unique_tangent_root
  have hθ : θ∈Ioo (0:ℝ) 1 :=
    ⟨inflection_bounds.1.trans hθ'.1,hθ'.2.trans bracket_interior.2⟩
  let B := iterateK (rev F) (m-1) X
  let v := rateCut (N:=N)*(B*B).trace.re
  have hUrev : (∑ a, rev F a*(rev F a)ᴴ)=1 := by
    simpa only [rev,Matrix.conjTranspose_conjTranspose] using hTP
  have hv : v ∈ Icc (0:ℝ) 1 := actual_retention_in_unit (rev F) hUrev X hX hX2 (m-1)
  have hθ4 : θ^4<1 := by
    simpa using pow_lt_pow_left₀ hθ.2 hθ.1.le (by decide : 4≠0)
  have hSlope (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) (hD : 0≤tiltD s) :
      (m:ℝ)*(slopeLog s*v/(4*s^3)-tiltD s/2) ≤ 2*Real.log (Fintype.card N:ℝ) :=
    process_supporting_tangent_bound F hTP hU X hX hX2 hX0 m hReset hs hD rfl
  refine ⟨θ,hθ,hroot,?_⟩
  change (m:ℝ)*envelopeCandidate (θ^4) (secantL θ) L v ≤ _
  by_cases hvθ : v≤θ^4
  · have hD0 : 0≤tiltD θ := by rw [tiltD_eq_classical,hroot,zero_div]
    have hh := hSlope θ hθ hD0
    rw [tangent_at_root hθ hroot] at hh
    rw [envelope_value_low hvθ]
    exact hh
  · have hx : θ^4<v := lt_of_not_ge hvθ
    rw [envelope_value_high hx]
    by_cases hv1 : v=1
    · have hcont : Continuous (fun r : ℝ => (m:ℝ)*binaryShape r) :=
        continuous_const.mul binaryShape_continuous
      have htend : Tendsto (fun r : ℝ => (m:ℝ)*binaryShape r) (𝓝 (1:ℝ))
          (𝓝 ((m:ℝ)*binaryShape 1)) := hcont.continuousAt
      have hlim : Tendsto (fun r : ℝ => (m:ℝ)*binaryShape r) (𝓝[<] (1:ℝ))
          (𝓝 ((m:ℝ)*binaryShape 1)) := htend.mono_left nhdsWithin_le_nhds
      have hclose : Ioo θ (1:ℝ) ∈ 𝓝[<] (1:ℝ) := by
        have hl : Ioi θ ∈ 𝓝[<] (1:ℝ) := nhdsWithin_le_nhds (Ioi_mem_nhds hθ.2)
        have hr : Iio (1:ℝ) ∈ 𝓝[<] (1:ℝ) := self_mem_nhdsWithin
        exact Filter.inter_mem hl hr
      have hsmall : ∀ᶠ r in 𝓝[<] (1:ℝ),
          (m:ℝ)*binaryShape r ≤ 2*Real.log (Fintype.card N:ℝ) := by
        filter_upwards [hclose] with r hr
        have hr' : r ∈ Ioo (0:ℝ) 1 := ⟨hθ.1.trans hr.1,hr.2⟩
        have hDr : 0≤tiltD r := by rw [tiltD_eq_classical]; exact div_nonneg (hpos r hr).le (by norm_num)
        have hh := hSlope r hr' hDr
        rw [hv1] at hh
        have hpow : r^4≤1 := by
          simpa using pow_le_pow_left₀ hr'.1.le hr'.2.le 4
        have hmono : slopeLog r*r^4/(4*r^3)-tiltD r/2 ≤
            slopeLog r*1/(4*r^3)-tiltD r/2 := by
          exact sub_le_sub_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (slopeLog_pos hr').le)
            (mul_nonneg (by norm_num) (pow_nonneg hr'.1.le _))) _
        rw [tangent_at_matching hr'.1] at hmono
        exact (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg m)).trans hh
      have hh := le_of_tendsto hlim hsmall
      rw [binaryShape_endpoints.2] at hh
      rw [hv1,L_one]
      exact hh
    · let s := fourthRoot v
      have hv' : v∈Ioo (0:ℝ) 1 := ⟨(pow_pos hθ.1 4).trans hx,lt_of_le_of_ne hv.2 hv1⟩
      have hs := fourthRoot_unit hv'
      have hPow : s^4=v := fourthRoot_pow_four hv.1
      have hθs : θ<s := by
        by_contra! hle
        have hh := pow_le_pow_left₀ hs.1.le hle 4
        rw [hPow] at hh
        exact (not_le_of_gt hx) hh
      have hDs : 0≤tiltD s := by
        rw [tiltD_eq_classical]
        exact div_nonneg (hpos s ⟨hθs,hs.2⟩).le (by norm_num)
      have hh := hSlope s hs hDs
      have ht := tangent_at_matching hs.1
      rw [hPow] at ht
      rw [ht] at hh
      exact hh

#print axioms tiltD_eq_classical
#print axioms tangent_at_matching
#print axioms tangent_at_root
#print axioms quantum_tracial_full_reset_bound

end QuantumEnvelopeConverseProof
end ForgettingQuantum
