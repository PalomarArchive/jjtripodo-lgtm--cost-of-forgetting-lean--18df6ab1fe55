module

public import ForgettingClassicalAffineVariance

/-! Pure Shannon transposition for the actual two-row table. No PFR
conditional theorem needs to be reconstructed for the modified input law. -/
@[expose] public section

namespace ForgettingClassicalTwoRowEntropy
open Set
open ForgettingClassicalTwoSupport (fibre)
open ForgettingClassicalFixedChannel
open ForgettingClassicalPFRFixedObjective (signCode)
open ForgettingClassicalPFRBinaryEntropy (binary_mass_entropy)
open ForgettingClassicalBinaryTent (f)
noncomputable section

theorem negMulLog_mul_nonneg {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    Real.negMulLog (x*y)= y*Real.negMulLog x+x*Real.negMulLog y := by
  rcases hx.eq_or_lt with h | hx
  · simp [← h]
  rcases hy.eq_or_lt with h | hy
  · simp [← h]
  unfold Real.negMulLog
  rw [Real.log_mul hx.ne' hy.ne']
  ring

theorem binary_column_entropy (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    Real.negMulLog x+Real.negMulLog y =
      Real.negMulLog (x+y)+(x+y)*(Real.log 2-f (posterior (x+y) (x-y))) := by
  by_cases hh : x+y=0
  · have e : x=0 := by linarith
    have e' : y=0 := by linarith
    simp [e,e']
  have hd : 0<x+y := lt_of_le_of_ne (add_nonneg hx hy) (fun e => hh e.symm)
  let d := x+y
  let u := x/d
  let v := y/d
  have hU : 0≤u := div_nonneg hx hd.le
  have hV : 0≤v := div_nonneg hy hd.le
  have hS : u+v=1 := by
    change x/d+y/d=1
    rw [← add_div]
    exact div_self hh
  have hX : d*u=x := by dsimp [u,d]; field_simp [hh]
  have hY : d*v=y := by dsimp [v,d]; field_simp [hh]
  have hp : posterior d (x-y)=u-v := by unfold posterior u v; ring
  change _ = Real.negMulLog d+d*(Real.log 2-f (posterior d (x-y)))
  rw [← hX,← hY,negMulLog_mul_nonneg hd.le hU,negMulLog_mul_nonneg hd.le hV]
  have hr : posterior d (d*u-d*v)=u-v := by rw [hX,hY]; exact hp
  rw [hr,← binary_mass_entropy hU hV hS]
  calc
    _ = (u+v)*Real.negMulLog d+d*(Real.negMulLog u+Real.negMulLog v) := by ring
    _ = _ := by rw [hS,one_mul]

theorem fixedInfo_bool_eq_weighted_bias {U : Type} [Fintype U]
    (K : Bool → U → ℝ) (p : Bool → ℝ) (hp : ∀ i,0≤p i) (hp1 : ∑ i,p i=1)
    (hK : ∀ i u,0≤K i u) (hn : ∀ i,∑ u,K i u=1) :
    fixedInfo K p =
      (∑ u,outMass K p u*f (posterior (outMass K p u) (outMoment K signCode p u))) -
        f (∑ b,p b*signCode b) := by
  classical
  let d := outMass K p
  let n := outMoment K signCode p
  let J := ∑ b,∑ u,Real.negMulLog (p b*K b u)
  have hr : J = tableEntropy p+∑ b,p b*tableEntropy (K b) := by
    unfold J tableEntropy
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    simp_rw [negMulLog_mul_nonneg (hp b) (hK b _)]
    rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hn b,one_mul]
  have hd : ∑ u,d u=1 := by
    have H := total_output K signCode (∑ b,p b*signCode b) hn
      (show p∈fibre signCode _ from ⟨hp,hp1,rfl⟩)
    exact H.1
  have hcolumn (u : U) : (∑ b,Real.negMulLog (p b*K b u)) =
      Real.negMulLog (d u)+d u*(Real.log 2-f (posterior (d u) (n u))) := by
    have E := binary_column_entropy (p true*K true u) (p false*K false u)
      (mul_nonneg (hp true) (hK true u)) (mul_nonneg (hp false) (hK false u))
    simpa [Fintype.sum_bool,d,n,outMass,outMoment,signCode,add_comm,sub_eq_add_neg] using E
  have hc : J = tableEntropy d+Real.log 2-∑ u,d u*f (posterior (d u) (n u)) := by
    unfold J tableEntropy
    rw [Finset.sum_comm]
    simp only [hcolumn,Finset.sum_add_distrib,mul_sub,Finset.sum_sub_distrib,
      ← Finset.sum_mul,hd,one_mul]
    ring
  have hprior : tableEntropy p=Real.log 2-f (∑ b,p b*signCode b) := by
    have H := binary_mass_entropy (hp true) (hp false) (by
      simpa [Fintype.sum_bool,add_comm] using hp1)
    simpa [tableEntropy,Fintype.sum_bool,signCode,add_comm,sub_eq_add_neg] using H
  change tableEntropy d-(∑ b,p b*tableEntropy (K b)) =
    (∑ u,d u*f (posterior (d u) (n u)))-f (∑ b,p b*signCode b)
  linarith

#print axioms ForgettingClassicalTwoRowEntropy.fixedInfo_bool_eq_weighted_bias
end
end ForgettingClassicalTwoRowEntropy
