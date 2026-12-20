module

public import CostOfForgettingDefs

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! Binary Jensen-gap comparison using a monotone primitive. No improper
integration, layer-cake/Tonelli, or entropy-specific rearrangement axiom.
Source-stage only; no Lean replay is claimed. -/
@[expose] public section

namespace ForgettingClassicalBinaryTent
open Real Set
noncomputable section


def k (x : ℝ) : ℝ := 1/(1-x^2)

theorem f_zero : f 0=0 := by norm_num [f]

theorem f_neg (x : ℝ) : f (-x)=f x := by
  unfold f
  rw [show 1+(-x)=1-x by ring,show 1-(-x)=1+x by ring]
  ring

theorem g_neg (x : ℝ) : g (-x) = -g x := by
  unfold g
  rw [show 1+(-x)=1-x by ring,show 1-(-x)=1+x by ring]
  ring

theorem f_continuous : Continuous f := by
  unfold f
  exact ((Real.continuous_mul_log.comp (continuous_const.add continuous_id)).add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).div_const 2

theorem f_hasDerivAt (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) : HasDerivAt f (g x) x := by
  have hp : 1+x ≠ 0 := by linarith [hx.1]
  have hm : 1-x ≠ 0 := by linarith [hx.2]
  have hPlus := (hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)
  have hMinus := (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)
  have hLogPlus := (Real.hasDerivAt_log hp).comp x hPlus
  have hLogMinus := (Real.hasDerivAt_log hm).comp x hMinus
  convert ((hPlus.mul hLogPlus).add (hMinus.mul hLogMinus)).div_const 2 using 1
  · rfl
  · unfold g
    simp only [Pi.add_apply, Pi.sub_apply, id_eq, Function.comp_apply, zero_add, zero_sub]
    field_simp [hp,hm]; ring

theorem g_hasDerivAt (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) : HasDerivAt g (k x) x := by
  have hp : 1+x ≠ 0 := by linarith [hx.1]
  have hm : 1-x ≠ 0 := by linarith [hx.2]
  have hden : 1-x^2≠0 := by
    rw [show 1-x^2=(1+x)*(1-x) by ring]
    exact mul_ne_zero hp hm
  have hPlus := (hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)
  have hMinus := (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)
  have hLogPlus := (Real.hasDerivAt_log hp).comp x hPlus
  have hLogMinus := (Real.hasDerivAt_log hm).comp x hMinus
  convert (hLogPlus.sub hLogMinus).div_const 2 using 1
  · rfl
  · unfold k
    field_simp [hp,hm,hden]; ring

/-- Monotonicity via actual point derivatives on a closed interval.
Endpoint continuity is earned from the same derivative witness. -/
private theorem mono_closed {F F' : ℝ → ℝ} {l r : ℝ}
    (hder : ∀ x ∈ Icc l r, HasDerivAt F (F' x) x)
    (hsgn : ∀ x ∈ Icc l r,0≤F' x) : MonotoneOn F (Icc l r) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc l r)
  · exact fun x hx => (hder x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hder x (interior_subset hx)).hasDerivWithinAt
  · exact fun x hx => hsgn x (interior_subset hx)

/-- Centered interval has least slope increment among equal-width
intervals inside (-1,1). For center c≥0 the derivative with respect to c
is k(c+s)−k(c−s)≥0 from squares. Negative c follows by oddness of g. -/
theorem centered_slope_increment (c s : ℝ) (hs : 0≤s) (hc : |c|+s<1) :
    g s-g (-s) ≤ g (c+s)-g (c-s) := by
  let L : ℝ → ℝ := fun x => g (x+s)-g (x-s)
  let L' : ℝ → ℝ := fun x => k (x+s)-k (x-s)
  have hDom (x : ℝ) (hx : x∈Icc 0 |c|) :
      x+s∈Ioo (-1:ℝ) 1 ∧ x-s∈Ioo (-1:ℝ) 1 := by
    have h₀ := hx.1
    have h₁ := hx.2
    have h₂ := abs_nonneg c
    constructor <;> constructor <;> linarith
  have hDer (x : ℝ) (hx : x∈Icc 0 |c|) : HasDerivAt L (L' x) x := by
    obtain ⟨hp,hm⟩ := hDom x hx
    have hPlus := (hasDerivAt_id x).add_const s
    have hMinus := (hasDerivAt_id x).sub_const s
    have hDerSub := ((g_hasDerivAt (x+s) hp).comp x hPlus).sub
      ((g_hasDerivAt (x-s) hm).comp x hMinus)
    convert hDerSub using 1 <;> simp [L,L',Function.comp_def]
    funext y
    rfl
  have hSgn (x : ℝ) (hx : x∈Icc 0 |c|) : 0≤L' x := by
    obtain ⟨hp,hm⟩ := hDom x hx
    have hn : 0<1-(x+s)^2 := by
      nlinarith [mul_pos (by linarith [hp.1] : 0<1+(x+s)) (by linarith [hp.2] : 0<1-(x+s))]
    have horder : 1-(x+s)^2 ≤ 1-(x-s)^2 := by
      nlinarith [mul_nonneg hx.1 hs]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hn horder)
  have hm := mono_closed hDer hSgn
  have h₀ : 0 ∈ Icc (0:ℝ) |c| := ⟨le_rfl,abs_nonneg c⟩
  have h₁ : |c| ∈ Icc (0:ℝ) |c| := ⟨abs_nonneg c,le_rfl⟩
  have he : L (-c)=L c := by
    unfold L
    rw [show -c+s=-(c-s) by ring,show -c-s=-(c+s) by ring,g_neg,g_neg]
    ring
  have hL : L |c|=L c := by
    rcases le_total 0 c with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,he]
  have H := hm h₀ h₁ (abs_nonneg c)
  rw [hL] at H
  simpa [L] using H

/-- Interior two-value Jensen gap. The primitive difference avoids
an analytic cast of a triangular density or use of Tonelli. -/
theorem binary_tent_interior (a b μ : ℝ) (ha : 0≤a) (hμ : μ∈Ioo (-1:ℝ) 1)
    (hlo : -1<b-a) (hhi : b+a<1) :
    (1-μ^2)*f a ≤ (1+μ)/2*f (b+a)+(1-μ)/2*f (b-a)-f (b+a*μ) := by
  let t := b+a*μ
  let r := 1-μ
  let l := 1+μ
  have hr : 0<r := by dsimp [r]; linarith [hμ.2]
  have hl : 0<l := by dsimp [l]; linarith [hμ.1]
  have hprod : 0<r*l := mul_pos hr hl
  let P : ℝ → ℝ := fun s => f (t+r*s)/r + f (t-l*s)/l - (f s+f (-s))
  let P' : ℝ → ℝ := fun s => g (t+r*s)-g (t-l*s)-(g s-g (-s))
  have hsDom (s : ℝ) (hs : s ∈ Icc 0 a) :
      t+r*s∈Ioo (-1:ℝ) 1 ∧ t-l*s∈Ioo (-1:ℝ) 1 ∧
        s∈Ioo (-1:ℝ) 1 ∧ -s∈Ioo (-1:ℝ) 1 := by
    have hu := mul_le_mul_of_nonneg_left hs.2 hr.le
    have hv := mul_le_mul_of_nonneg_left hs.2 hl.le
    have h₁ : b-a ≤ t-l*s := by dsimp [t,l] at hv ⊢; nlinarith
    have h₂ : t+r*s ≤ b+a := by dsimp [t,r] at hu ⊢; nlinarith
    have h₃ : t-l*s≤t+r*s := by
      linarith [mul_nonneg hr.le hs.1,mul_nonneg hl.le hs.1]
    have hA : a<1 := by linarith
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
      ⟨by linarith [hs.1],by linarith [hs.2]⟩,
      ⟨by linarith [hs.2],by linarith [hs.1]⟩⟩
  have hDer (s : ℝ) (hs : s∈Icc 0 a) : HasDerivAt P (P' s) s := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hsDom s hs
    have hR := (hasDerivAt_const s t).add ((hasDerivAt_id s).const_mul r)
    have hL := (hasDerivAt_const s t).sub ((hasDerivAt_id s).const_mul l)
    have h₁' := ((f_hasDerivAt (t+r*s) h₁).comp s hR).div_const r
    have h₂' := ((f_hasDerivAt (t-l*s) h₂).comp s hL).div_const l
    have h₄' := (f_hasDerivAt (-s) h₄).comp s (hasDerivAt_id s).neg
    convert ((h₁'.add h₂').sub ((f_hasDerivAt s h₃).add h₄')) using 1
    · rfl
    · unfold P'
      field_simp [hr.ne',hl.ne']; ring
  have hSgn (s : ℝ) (hs : s∈Icc 0 a) : 0≤P' s := by
    let c := t-μ*s
    obtain ⟨h₁,h₂,_,_⟩ := hsDom s hs
    have e₁ : c+s=t+r*s := by dsimp [c,r]; ring
    have e₂ : c-s=t-l*s := by dsimp [c,l]; ring
    have hc : |c|+s<1 := by
      have H : |c|<1-s := abs_lt.mpr ⟨by linarith [h₂.1],by linarith [h₁.2]⟩
      linarith
    have H := centered_slope_increment c s hs.1 hc
    rw [e₁,e₂] at H
    exact sub_nonneg.mpr H
  have hp := mono_closed hDer hSgn
  have H := hp (show 0∈Icc (0:ℝ) a from ⟨le_rfl,ha⟩)
    (show a∈Icc (0:ℝ) a from ⟨ha,le_rfl⟩) ha
  have e₁ : t+r*a=b+a := by dsimp [t,r]; ring
  have e₂ : t-l*a=b-a := by dsimp [t,l]; ring
  have H' := mul_le_mul_of_nonneg_left H hprod.le
  dsimp only [P] at H'
  rw [e₁,e₂,f_neg a] at H'
  simp only [mul_zero,add_zero,sub_zero,neg_zero,f_zero] at H'
  have H'' : l*f t+r*f t ≤ l*f (b+a)+r*f (b-a)-2*(r*l)*f a := by
    convert H' using 1 <;> field_simp [hr.ne',hl.ne']; ring
  dsimp [r,l,t] at H''
  nlinarith only [H'']

/-- Closed endpoints by shrinking the two locations together and using
continuity of x log x at zero. The degenerate bias endpoints are exact
zero-gap identities, not unverified f'' endpoint evaluations. -/
theorem binary_tent_closed (a b μ : ℝ) (ha : 0≤a) (hμ : μ∈Icc (-1:ℝ) 1)
    (hlo : -1≤b-a) (hhi : b+a≤1) :
    (1-μ^2)*f a ≤ (1+μ)/2*f (b+a)+(1-μ)/2*f (b-a)-f (b+a*μ) := by
  by_cases hL : μ = -1
  · subst μ
    simp [sub_eq_add_neg]
  by_cases hR : μ = 1
  · subst μ
    simp
  have hμ' : μ∈Ioo (-1:ℝ) 1 :=
    ⟨lt_of_le_of_ne hμ.1 (fun h => hL h.symm),lt_of_le_of_ne hμ.2 hR⟩
  let Q : ℝ → ℝ := fun k =>
    (1+μ)/2*f (k*b+k*a)+(1-μ)/2*f (k*b-k*a)-f (k*b+k*a*μ)-(1-μ^2)*f (k*a)
  have hc : Continuous Q := by
    have h₁ : Continuous (fun k : ℝ => k*b+k*a) := by fun_prop
    have h₂ : Continuous (fun k : ℝ => k*b-k*a) := by fun_prop
    have h₃ : Continuous (fun k : ℝ => k*b+k*a*μ) := by fun_prop
    have h₄ : Continuous (fun k : ℝ => k*a) := by fun_prop
    exact (((continuous_const.mul (f_continuous.comp h₁)).add
      (continuous_const.mul (f_continuous.comp h₂))).sub
        (f_continuous.comp h₃)).sub (continuous_const.mul (f_continuous.comp h₄))
  have hsub : Ioo (0:ℝ) 1 ⊆ {k : ℝ | 0≤Q k} := by
    intro x hx
    have hlo' : -1<x*b-x*a := by
      have H := mul_le_mul_of_nonneg_left hlo hx.1.le
      nlinarith [hx.2]
    have hhi' : x*b+x*a<1 := by
      have H := mul_le_mul_of_nonneg_left hhi hx.1.le
      nlinarith [hx.2]
    exact sub_nonneg.mpr
      (binary_tent_interior (x*a) (x*b) μ (mul_nonneg hx.1.le ha) hμ' hlo' hhi')
  have hclosure : (1:ℝ)∈closure (Ioo (0:ℝ) 1) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let δ := min (ε/2) (1/2)
    have hd : 0<δ := lt_min (by linarith) (by norm_num)
    have hd1 : δ≤1/2 := min_le_right _ _
    have hde : δ≤ε/2 := min_le_left _ _
    refine ⟨1-δ,⟨by linarith,by linarith⟩,?_⟩
    rw [Real.dist_eq]
    have H : |1-(1-δ)|=δ := by rw [show 1-(1-δ)=δ by ring,abs_of_pos hd]
    linarith
  have H := closure_minimal hsub (isClosed_le continuous_const hc) hclosure
  exact sub_nonneg.mp (by simpa [Q] using H)

#print axioms ForgettingClassicalBinaryTent.binary_tent_closed
#print axioms ForgettingClassicalBinaryTent.f_hasDerivAt
#print axioms ForgettingClassicalBinaryTent.g_hasDerivAt
#print axioms ForgettingClassicalBinaryTent.centered_slope_increment
#print axioms ForgettingClassicalBinaryTent.binary_tent_interior
end
end ForgettingClassicalBinaryTent
