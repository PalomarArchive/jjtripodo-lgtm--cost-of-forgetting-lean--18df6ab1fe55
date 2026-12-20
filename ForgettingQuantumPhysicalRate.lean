module

public import ForgettingQuantumEnvelopeConverseProof
public import ForgettingQuantumDensityResetBridgeProof
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.NormNum

@[expose] public section

open Set Matrix
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace PhysicalRate
open KrausReplayProof ProcessTwoCutProof DensityResetBridgeProof QuantumEnvelopeConverseProof
open ForgettingClassicalEnvelopeCurvature ForgettingClassicalEnvelopeExplicit

theorem finite_qubit_units (m : ℕ) (C logd : ℝ)
    (h : (m:ℝ)*C≤2*logd) :
    (m:ℝ)*(C/(2*Real.log 2))≤logd/Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : 0 < 2*Real.log 2 := mul_pos (by norm_num) hl
  have hh := div_le_div_of_nonneg_right h h2.le
  have hL : (m:ℝ)*(C/(2*Real.log 2)) = ((m:ℝ)*C)/(2*Real.log 2) := by ring
  have hR : (2*logd)/(2*Real.log 2)=logd/Real.log 2 := by
    field_simp [hl.ne']
  rwa [hL,← hR]

/-- Physical density-state input and finite output in nats and physical qubits.
Asymptotic achievability is independent of this finite converse. -/
theorem quantum_tracial_density_reset_bound {N K : Type*}
    [Fintype N] [DecidableEq N] [Nonempty N] [Fintype K]
    (F : K → Matrix N N ℂ) (hTP : (∑ a, (F a)ᴴ*F a)=1)
    (hU : (∑ a, F a*(F a)ᴴ)=1)
    (X : Matrix N N ℂ) (hX : X.IsHermitian) (hX2 : X*X=1) (hX0 : X.trace=0)
    (m : ℕ)
    (hStateReset : ∀ A : Matrix N N ℂ, A.PosSemidef → A.trace.re=1 →
      iterateK F m A=(rateCut (N:=N):ℂ) • (1:Matrix N N ℂ)) :
    ∃ θ∈Ioo (0:ℝ) 1, H θ=0 ∧
      let B := iterateK (rev F) (m-1) X
      let v := rateCut (N:=N)*(B*B).trace.re
      let C := envelopeCandidate (θ^4) (secantL θ) L
      (m:ℝ)*C v≤2*Real.log (Fintype.card N:ℝ) ∧
      (m:ℝ)*(C v/(2*Real.log 2))≤Real.log (Fintype.card N:ℝ)/Real.log 2 := by
  have hReset := density_reset_produces_observable_reset F m (rateCut (N:=N):ℂ) hStateReset
  obtain ⟨θ,hθ,hr,hn⟩ :=
    quantum_tracial_full_reset_bound F hTP hU X hX hX2 hX0 m hReset
  exact ⟨θ,hθ,hr,hn,finite_qubit_units _ _ _ hn⟩

#print axioms finite_qubit_units
#print axioms quantum_tracial_density_reset_bound

end PhysicalRate
end ForgettingQuantum
