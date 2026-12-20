module

public import ForgettingQuantumOppositeCurvatureProof
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Sqrt
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.NormNum

@[expose] public section

open Set Filter

namespace ForgettingQuantum
namespace OppositeEndpointProof
open OppositeCurvatureProof

/-- The endpoint-correct even binary entropy deficit in nats. -/
noncomputable def binaryShape (x : ℝ) : ℝ :=
  ((1+x)*Real.log (1+x)+(1-x)*Real.log (1-x))/2

theorem binaryShape_eq_signedEntropy {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    binaryShape x = signedEntropy x := by
  have hd := denominators hx
  have hr : 1-x^2 = (1+x)*(1-x) := by ring
  unfold binaryShape signedEntropy slopeLog
  rw [hr, Real.log_mul hd.1.ne' hd.2.1.ne']
  ring

theorem binaryShape_continuous : Continuous binaryShape := by
  have cplus : Continuous (fun x : ℝ => 1+x) := continuous_const.add continuous_id
  have cminus : Continuous (fun x : ℝ => 1-x) := continuous_const.sub continuous_id
  exact ((Real.continuous_mul_log.comp cplus).add
    (Real.continuous_mul_log.comp cminus)).div_const 2

theorem binaryShape_endpoints : binaryShape 0 = 0 ∧ binaryShape 1 = Real.log 2 := by
  constructor
  · simp [binaryShape]
  · unfold binaryShape
    have ht : (1:ℝ)+1 = 2 := by norm_num
    rw [ht, sub_self, zero_mul, add_zero]
    ring

theorem binaryShape_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt binaryShape (slopeLog x) x := by
  apply (signedEntropy_deriv ⟨hx.1.le,hx.2⟩).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact binaryShape_eq_signedEntropy ⟨hy.1.le,hy.2⟩

theorem slopeLog_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < slopeLog x := by
  have hb : 0 < 1-x := sub_pos.mpr hx.2
  have hl : Real.log (1-x) < Real.log (1+x) :=
    Real.strictMonoOn_log hb (show 0 < 1+x by linarith only [hx.1]) (show 1-x < 1+x by linarith only [hx.1])
  unfold slopeLog
  linarith only [hl]

theorem binaryShape_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < binaryShape x := by
  have hm := strictMonoOn_of_deriv_pos (convex_Icc (0:ℝ) x)
    binaryShape_continuous.continuousOn (fun y hy => by
      rw [interior_Icc] at hy
      have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hy.1,hy.2.trans hx.2⟩
      rw [(binaryShape_deriv hy').deriv]
      exact slopeLog_pos hy')
  have hh := hm ⟨le_rfl,hx.1.le⟩ ⟨hx.1.le,le_rfl⟩ hx.1
  simpa only [binaryShape_endpoints.1] using hh

theorem sqrtShape_continuous (D : ℝ) : Continuous (fun x => Real.sqrt (binaryShape x+D)) :=
  Real.continuous_sqrt.comp (binaryShape_continuous.add continuous_const)

theorem sqrtShape_deriv {x D : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hD : 0 ≤ D) :
    HasDerivAt (fun y => Real.sqrt (binaryShape y+D))
      (slopeLog x/(2*Real.sqrt (binaryShape x+D))) x :=
  ((binaryShape_deriv hx).add_const D).sqrt
    (add_pos_of_pos_of_nonneg (binaryShape_pos hx) hD).ne'

#print axioms binaryShape_eq_signedEntropy
#print axioms binaryShape_continuous
#print axioms binaryShape_endpoints
#print axioms binaryShape_deriv
#print axioms slopeLog_pos
#print axioms binaryShape_pos
#print axioms sqrtShape_continuous
#print axioms sqrtShape_deriv

end OppositeEndpointProof
end ForgettingQuantum

