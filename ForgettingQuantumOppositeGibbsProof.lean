module

public import ForgettingQuantumSignPartitionProof
public import ForgettingQuantumOppositeScalarMajorantProof
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.NormNum

@[expose] public section

open Set

namespace ForgettingQuantum
namespace OppositeGibbsProof
open OppositeCurvatureProof OppositeEndpointProof BinaryTentReuseProof OppositeScalarMajorantProof

theorem tiltedSignIdentity {z : ℝ} (hz : z ∈ Ioo (-1:ℝ) 1) (y : ℝ) :
    ∃ a ∈ Icc (-1:ℝ) 1, Real.log (signPartition z y) = y*a-signBregman a z := by
  let P := (1+z)*Real.exp y
  let M := (1-z)*Real.exp (-y)
  let N := (P+M)/2
  let a := (P-M)/(P+M)
  have hzp : 0 < 1+z := by linarith only [hz.1]
  have hzm : 0 < 1-z := by linarith only [hz.2]
  have hp : 0 < P := mul_pos hzp (Real.exp_pos _)
  have hm : 0 < M := mul_pos hzm (Real.exp_pos _)
  have hsum : 0 < P+M := add_pos hp hm
  have hn : 0 < N := div_pos hsum (by norm_num)
  have hapos : 1+a = P/N := by
    unfold a N
    field_simp [hsum.ne']; ring
  have hamin : 1-a = M/N := by
    unfold a N
    field_simp [hsum.ne']; ring
  have ha : a ∈ Icc (-1:ℝ) 1 := by
    constructor
    · have h0 : 0 < 1+a := by rw [hapos]; exact div_pos hp hn
      linarith only [h0]
    · have h0 : 0 < 1-a := by rw [hamin]; exact div_pos hm hn
      linarith only [h0]
  have hlp : Real.log (1+a) = Real.log (1+z)+y-Real.log N := by
    rw [hapos, Real.log_div hp.ne' hn.ne']
    unfold P
    rw [Real.log_mul hzp.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hlm : Real.log (1-a) = Real.log (1-z)-y-Real.log N := by
    rw [hamin, Real.log_div hm.ne' hn.ne']
    unfold M
    rw [Real.log_mul hzm.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  exact ⟨a,ha,by
    change Real.log N = y*a-signBregman a z
    unfold signBregman binaryShape slopeLog
    rw [hlp,hlm]
    ring⟩

theorem signPartition_one (y : ℝ) : signPartition 1 y = Real.exp y := by
  unfold signPartition
  ring

theorem signPartition_neg_one (y : ℝ) : signPartition (-1) y = Real.exp (-y) := by
  unfold signPartition
  ring

theorem quantum_scalar_gibbs_majorant {s z D : ℝ}
    (hs : s ∈ Ioo (0:ℝ) 1) (hz : z ∈ Icc (-1:ℝ) 1)
    (hD : 0 ≤ D) (hDval : D = slopeLog s*s/2-2*binaryShape s) :
    ∃ γ : ℝ, ∀ x : ℝ,
      Real.log (signPartition z (slopeLog s*x)) ≤
        D+2*binaryShape s*|x|+(binaryShape s+D)*x^2+γ*x := by
  have hJ := (binaryShape_pos hs).le
  have hbase (x : ℝ) : 0 ≤ D+2*binaryShape s*|x|+(binaryShape s+D)*x^2 := by
    exact add_nonneg (add_nonneg hD (mul_nonneg (mul_nonneg zero_le_two hJ) (abs_nonneg _)))
      (mul_nonneg (add_nonneg hJ hD) (sq_nonneg _))
  by_cases hleft : z = -1
  · subst z
    refine ⟨-slopeLog s,fun x => ?_⟩
    rw [signPartition_neg_one,Real.log_exp]
    linarith only [hbase x]
  by_cases hright : z = 1
  · subst z
    refine ⟨slopeLog s,fun x => ?_⟩
    rw [signPartition_one,Real.log_exp]
    linarith only [hbase x]
  have hz' : z ∈ Ioo (-1:ℝ) 1 := ⟨lt_of_le_of_ne hz.1 (Ne.symm hleft),
    lt_of_le_of_ne hz.2 hright⟩
  obtain ⟨γ,hγ⟩ := oppositeLinearCharge hs hz' hD hDval
  refine ⟨γ,fun x => ?_⟩
  obtain ⟨a,ha,he⟩ := tiltedSignIdentity hz' (slopeLog s*x)
  rw [he]
  simpa only [mul_right_comm (slopeLog s) x a] using hγ a ha x

#print axioms tiltedSignIdentity
#print axioms signPartition_one
#print axioms signPartition_neg_one
#print axioms quantum_scalar_gibbs_majorant

end OppositeGibbsProof
end ForgettingQuantum

