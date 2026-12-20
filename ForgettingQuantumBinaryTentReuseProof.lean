module

public import ForgettingQuantumOppositePairProof
public import ForgettingClassicalBinaryTent
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.NormNum

@[expose] public section

open Set

namespace ForgettingQuantum
namespace BinaryTentReuseProof
open OppositeEndpointProof OppositeCurvatureProof OppositePairProof

noncomputable def signBregman (x z : ℝ) : ℝ :=
  binaryShape x - binaryShape z - slopeLog z*(x-z)

theorem scalarTentAligned {r w p : ℝ} (hr : r ∈ Icc (-1:ℝ) 1)
    (hw : w ∈ Icc (-1:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) (hrw : w ≤ r) :
    4*p*(1-p)*binaryShape ((r-w)/2) ≤
      p*binaryShape r + (1-p)*binaryShape w - binaryShape (p*r+(1-p)*w) := by
  let a := (r-w)/2
  let b := (r+w)/2
  let μ := 2*p-1
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hrw) (by norm_num)
  have hμ : μ ∈ Icc (-1:ℝ) 1 := by
    constructor
    · change -1 ≤ 2*p-1
      linarith only [hp.1]
    · change 2*p-1 ≤ 1
      linarith only [hp.2]
  have hra : b+a = r := by unfold a b; ring
  have hwa : b-a = w := by unfold a b; ring
  have hm : b+a*μ = p*r+(1-p)*w := by unfold a b μ; ring
  have hl : (1+μ)/2 = p := by unfold μ; ring
  have hh : (1-μ)/2 = 1-p := by unfold μ; ring
  have hd : 1-μ^2 = 4*p*(1-p) := by unfold μ; ring
  have h := ForgettingClassicalBinaryTent.binary_tent_closed a b μ ha hμ
    (hwa.symm ▸ hw.1) (hra.symm ▸ hr.2)
  rw [hra,hwa,hm,hl,hh,hd] at h
  exact h

theorem scalarTent {r w p : ℝ} (hr : r ∈ Icc (-1:ℝ) 1)
    (hw : w ∈ Icc (-1:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) :
    4*p*(1-p)*binaryShape (|r-w|/2) ≤
      p*binaryShape r + (1-p)*binaryShape w - binaryShape (p*r+(1-p)*w) := by
  rcases le_total w r with h | h
  · simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using scalarTentAligned hr hw hp h
  · have hp' : 1-p ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hp.2, by linarith only [hp.1]⟩
    have he : |r-w| = w-r := by rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
    have ht := scalarTentAligned hw hr hp' h
    rw [he]
    have hm : (1-p)*w+(1-(1-p))*r = p*r+(1-p)*w := by ring
    rw [hm] at ht
    have hm' : 1-(1-p)=p := by ring
    rw [hm'] at ht
    nlinarith only [ht]

theorem bregman_mix_split (r w z p : ℝ) :
    p*signBregman r z+(1-p)*signBregman w z =
      p*binaryShape r+(1-p)*binaryShape w-binaryShape (p*r+(1-p)*w) +
        signBregman (p*r+(1-p)*w) z := by
  unfold signBregman
  ring

theorem rootPairFromBinaryTent {r w z D : ℝ}
    (hr : r ∈ Icc (-1:ℝ) 1) (hw : w ∈ Icc (-1:ℝ) 1) (hD : 0 ≤ D)
    (hpos : ∀ x ∈ Icc (-1:ℝ) 1, 0 ≤ signBregman x z)
    (hJ : 0 ≤ binaryShape (|r-w|/2)+D) :
    2*Real.sqrt (binaryShape (|r-w|/2)+D) ≤
      Real.sqrt (signBregman r z+D)+Real.sqrt (signBregman w z+D) := by
  apply rootPairFromJensen (add_nonneg (hpos r hr) hD) (add_nonneg (hpos w hw) hD) hD hJ
  intro p hp
  have hh := scalarTent hr hw ⟨hp.1.le,hp.2.le⟩
  have hpm : 0 ≤ 1-p := sub_nonneg.mpr hp.2.le
  have hmix : p*r+(1-p)*w ∈ Icc (-1:ℝ) 1 := by
    constructor
    · have hx := mul_le_mul_of_nonneg_left hr.1 hp.1.le
      have hy := mul_le_mul_of_nonneg_left hw.1 hpm
      linarith only [hx,hy]
    · have hx := mul_le_mul_of_nonneg_left hr.2 hp.1.le
      have hy := mul_le_mul_of_nonneg_left hw.2 hpm
      linarith only [hx,hy]
  rw [bregman_mix_split]
  linarith only [hh, hpos _ hmix]

#print axioms scalarTentAligned
#print axioms scalarTent
#print axioms bregman_mix_split
#print axioms rootPairFromBinaryTent

end BinaryTentReuseProof
end ForgettingQuantum

