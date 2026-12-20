module

public import ForgettingClassicalTwoSupport
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Source-only analytic provider for the exact fixed-channel objective in
CLASSICAL_CONVERSE.md. The finite table entropy/CMI identification and the
two-value lower bound itself are separate. No extra PFR dependency. -/
@[expose] public section

namespace ForgettingClassicalFixedChannel
open Finset Set
open ForgettingClassicalTwoSupport
open scoped BigOperators
noncomputable section

def perspective (mass moment : ℝ) : ℝ := moment^2/mass
def posterior (mass moment : ℝ) : ℝ := moment/mass

theorem weighted_centered_identity_positive
    (a b p q x y : ℝ) (hp : p≠0) (hq : q≠0) (hr : a*p+b*q≠0) :
    a*perspective p x+b*perspective q y-perspective (a*p+b*q) (a*x+b*y) =
      a*b*(q*x-p*y)^2/(p*q*(a*p+b*q)) := by
  unfold perspective
  field_simp [hp,hq,hr]; ring

/-- Perspective convexity on the supported cone, including null outputs.
The missing numerator on a zero-mass row is proved zero by its bounds. -/
theorem perspective_mix_le (a b p q x y : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hs : a+b=1)
    (hp : 0≤p) (hq : 0≤q) (hx : -p≤x ∧ x≤p) (hy : -q≤y ∧ y≤q) :
    perspective (a*p+b*q) (a*x+b*y) ≤ a*perspective p x+b*perspective q y := by
  by_cases ha0 : a=0
  · have hb1 : b=1 := by linarith
    simp [ha0,hb1]
  by_cases hb0 : b=0
  · have ha1 : a=1 := by linarith
    simp [ha1,hb0]
  by_cases hp0 : p=0
  · have hx0 : x=0 := by linarith [hx.1,hx.2]
    by_cases hq0 : q=0
    · have hy0 : y=0 := by linarith [hy.1,hy.2]
      simp [perspective,hp0,hq0,hx0,hy0]
    · rw [hp0,hx0]
      simp only [perspective,mul_zero,zero_add,zero_pow (by decide : (2:ℕ)≠0),zero_div]
      exact le_of_eq (by field_simp [hb0,hq0])
  by_cases hq0 : q=0
  · have hy0 : y=0 := by linarith [hy.1,hy.2]
    rw [hq0,hy0]
    simp only [perspective,mul_zero,add_zero,zero_pow (by decide : (2:ℕ)≠0),zero_div]
    exact le_of_eq (by field_simp [ha0,hp0])
  have hpp := lt_of_le_of_ne hp (fun h => hp0 h.symm)
  have hmix : 0<a*p+b*q :=
    add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (fun h => ha0 h.symm)) hpp) (mul_nonneg hb hq)
  apply sub_nonneg.mp
  rw [weighted_centered_identity_positive a b p q x y hp0 hq0 hmix.ne']
  exact div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
    (mul_nonneg (mul_nonneg hp hq) hmix.le)

theorem perspective_le_mass {p x : ℝ} (hp : 0≤p) (hx : -p≤x ∧ x≤p) :
    perspective p x≤p := by
  rcases eq_or_lt_of_le hp with hp0 | hp'
  · simp [perspective,← hp0]
  · unfold perspective
    apply (div_le_iff₀ hp').mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1] : 0≤p+x)]

variable {I U : Type*} [Fintype I] [DecidableEq I] [Fintype U]

def outMass (K : I → U → ℝ) (p : I → ℝ) (u : U) := ∑ i,p i*K i u
def outMoment (K : I → U → ℝ) (h p : I → ℝ) (u : U) := ∑ i,p i*K i u*h i

def tableEntropy {A : Type*} [Fintype A] (p : A → ℝ) : ℝ :=
  ∑ a,Real.negMulLog (p a)

def fixedInfo (K : I → U → ℝ) (p : I → ℝ) : ℝ :=
  tableEntropy (outMass K p) - ∑ i,p i*tableEntropy (K i)

def fixedVariance (K : I → U → ℝ) (h : I → ℝ) (t : ℝ) (p : I → ℝ) : ℝ :=
  (∑ u,perspective (outMass K p u) (outMoment K h p u))-t^2

def localObjective (K : I → U → ℝ) (h : I → ℝ) (t : ℝ)
    (f C : ℝ → ℝ) (p : I → ℝ) : ℝ :=
  fixedInfo K p+(∑ i,p i*f (h i))-f t-2*C (fixedVariance K h t p)

omit [DecidableEq I] in
theorem mix_feasible (h : I → ℝ) (t : ℝ) {p q : I → ℝ}
    (hp : p∈fibre h t) (hq : q∈fibre h t) {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) : a • p+b • q ∈ fibre h t := by
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)),?_,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,hp.2.1,hq.2.1,mul_one,hab]
  · change (∑ i, (a*p i+b*q i)*h i)=t
    calc
      _ = ∑ i, (a*(p i*h i)+b*(q i*h i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = t := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hp.2.2, hq.2.2, ← add_mul, hab, one_mul]

omit [DecidableEq I] [Fintype U] in
theorem outMass_mix (K : I → U → ℝ) (p q : I → ℝ) (a b : ℝ) (u : U) :
    outMass K (a • p+b • q) u=a*outMass K p u+b*outMass K q u := by
  simp only [outMass,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
    Finset.sum_add_distrib,Finset.mul_sum]

omit [DecidableEq I] [Fintype U] in
theorem outMoment_mix (K : I → U → ℝ) (h p q : I → ℝ) (a b : ℝ) (u : U) :
    outMoment K h (a • p+b • q) u=a*outMoment K h p u+b*outMoment K h q u := by
  simp only [outMoment,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
    Finset.sum_add_distrib,Finset.mul_sum]

omit [DecidableEq I] [Fintype U] in
theorem out_bounds (K : I → U → ℝ) (h : I → ℝ) (t : ℝ)
    (hK : ∀ i u,0≤K i u) (hh : ∀ i,-1≤h i ∧ h i≤1)
    {p : I → ℝ} (hp : p∈fibre h t) (u : U) :
    0≤outMass K p u ∧ -outMass K p u≤outMoment K h p u ∧
      outMoment K h p u≤outMass K p u := by
  have hn (i) : 0≤p i*K i u := mul_nonneg (hp.1 i) (hK i u)
  refine ⟨Finset.sum_nonneg (fun i _ => hn i),?_,?_⟩
  · unfold outMass outMoment
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    simpa using mul_le_mul_of_nonneg_left (hh i).1 (hn i)
  · unfold outMass outMoment
    apply Finset.sum_le_sum
    intro i _
    simpa using mul_le_mul_of_nonneg_left (hh i).2 (hn i)

omit [DecidableEq I] in
theorem total_output (K : I → U → ℝ) (h : I → ℝ) (t : ℝ)
    (norm : ∀ i,∑ u,K i u=1) {p : I → ℝ} (hp : p∈fibre h t) :
    (∑ u,outMass K p u)=1 ∧ (∑ u,outMoment K h p u)=t := by
  constructor
  · unfold outMass
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,norm,mul_one,hp.2.1]
  · unfold outMoment
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,← Finset.mul_sum,norm,mul_one,hp.2.2]

omit [DecidableEq I] in
theorem fixedVariance_range (K : I → U → ℝ) (h : I → ℝ) (t : ℝ)
    (hK : ∀ i u,0≤K i u) (norm : ∀ i,∑ u,K i u=1)
    (hh : ∀ i,-1≤h i ∧ h i≤1) {p : I → ℝ} (hp : p∈fibre h t) :
    fixedVariance K h t p∈Icc (0:ℝ) 1 := by
  let mass := outMass K p
  let m := outMoment K h p
  let z := fun u => posterior (mass u) (m u)
  have hT := total_output K h t norm hp
  have hpost (u : U) : mass u*z u=m u := by
    obtain ⟨h0,hl,hu⟩ := out_bounds K h t hK hh hp u
    by_cases hm : mass u=0
    · have e : m u=0 := by change -mass u≤m u at hl; change m u≤mass u at hu; linarith
      rw [hm,e,zero_mul]
    · unfold z posterior
      field_simp [hm]
  have hsq (u : U) : mass u*(z u)^2=perspective (mass u) (m u) := by
    by_cases hm : mass u=0
    · simp [perspective,hm]
    · unfold z posterior perspective
      field_simp [hm]
  have hc (u : U) : 0≤mass u*(z u-t)^2 :=
    mul_nonneg (out_bounds K h t hK hh hp u).1 (sq_nonneg _)
  have he (u : U) : mass u*(z u-t)^2 =
      perspective (mass u) (m u)-2*t*m u+mass u*t^2 := by
    linear_combination hsq u-2*t*hpost u
  constructor
  · have H : 0≤∑ u,mass u*(z u-t)^2 := Finset.sum_nonneg fun u _ => hc u
    simp_rw [he] at H
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.mul_sum,← Finset.sum_mul,hT.1,hT.2] at H
    unfold fixedVariance
    linarith
  · have H : (∑ u,perspective (mass u) (m u)) ≤ ∑ u,mass u :=
      Finset.sum_le_sum fun u _ =>
        let b := out_bounds K h t hK hh hp u
        perspective_le_mass b.1 b.2
    rw [hT.1] at H
    unfold fixedVariance
    linarith [sq_nonneg t]

omit [DecidableEq I] in
/-- Exact TWO-LAW finite variance convexity under a fixed channel and
fixed mean. The constant t² cancels because a+b=1. -/
theorem fixedVariance_mix (K : I → U → ℝ) (h : I → ℝ) (t : ℝ)
    (hK : ∀ i u,0≤K i u) (hh : ∀ i,-1≤h i ∧ h i≤1)
    {p q : I → ℝ} (hp : p∈fibre h t) (hq : q∈fibre h t)
    (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    fixedVariance K h t (a • p+b • q)≤
      a*fixedVariance K h t p+b*fixedVariance K h t q := by
  have H : (∑ u,perspective (outMass K (a • p+b • q) u) (outMoment K h (a • p+b • q) u)) ≤
      ∑ u, (a*perspective (outMass K p u) (outMoment K h p u)+
        b*perspective (outMass K q u) (outMoment K h q u)) := by
    apply Finset.sum_le_sum
    intro u _
    rw [outMass_mix,outMoment_mix]
    have hp' := out_bounds K h t hK hh hp u
    have hq' := out_bounds K h t hK hh hq u
    exact perspective_mix_le _ _ _ _ _ _ ha hb hab hp'.1 hq'.1 hp'.2 hq'.2
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at H
  unfold fixedVariance
  nlinarith [congrArg (fun r : ℝ => r*t^2) hab]

omit [DecidableEq I] in
/-- Shannon entropy of the channel output is concave, while the
conditional-on-input entropy average is linear in the input law. -/
theorem fixedInfo_mix (K : I → U → ℝ) (h : I → ℝ) (t : ℝ)
    (hK : ∀ i u,0≤K i u) (hh : ∀ i,-1≤h i ∧ h i≤1)
    {p q : I → ℝ} (hp : p∈fibre h t) (hq : q∈fibre h t)
    (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    a*fixedInfo K p+b*fixedInfo K q≤fixedInfo K (a • p+b • q) := by
  have H : (∑ u,(a*Real.negMulLog (outMass K p u)+b*Real.negMulLog (outMass K q u))) ≤
      ∑ u, Real.negMulLog (outMass K (a • p+b • q) u) := by
    apply Finset.sum_le_sum
    intro u _
    rw [outMass_mix]
    simpa [smul_eq_mul] using Real.concaveOn_negMulLog.2
      (out_bounds K h t hK hh hp u).1 (out_bounds K h t hK hh hq u).1 ha hb hab
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at H
  unfold fixedInfo tableEntropy
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
    Finset.sum_add_distrib,← Finset.mul_sum]
  linarith

omit [DecidableEq I] in
theorem localObjective_concave (K : I → U → ℝ) (h : I → ℝ) (t : ℝ)
    (f C : ℝ → ℝ) (hK : ∀ i u,0≤K i u) (norm : ∀ i,∑ u,K i u=1)
    (hh : ∀ i,-1≤h i ∧ h i≤1)
    (hC : ConvexOn ℝ (Icc (0:ℝ) 1) C) (hMono : MonotoneOn C (Icc (0:ℝ) 1)) :
    ConcaveOn ℝ (fibre h t) (localObjective K h t f C) := by
  refine ⟨?_,?_⟩
  · intro p hp q hq a b ha hb hab
    exact mix_feasible h t hp hq ha hb hab
  intro p hp q hq a b ha hb hab
  have hm := mix_feasible h t hp hq ha hb hab
  have hVp := fixedVariance_range K h t hK norm hh hp
  have hVq := fixedVariance_range K h t hK norm hh hq
  have hVm := fixedVariance_range K h t hK norm hh hm
  have hVab : a*fixedVariance K h t p+b*fixedVariance K h t q ∈ Icc (0:ℝ) 1 := by
    simpa [smul_eq_mul] using (convex_Icc (0:ℝ) 1) hVp hVq ha hb hab
  have H := hMono hVm hVab (fixedVariance_mix K h t hK hh hp hq a b ha hb hab)
  have HC : C (a*fixedVariance K h t p+b*fixedVariance K h t q) ≤
      a*C (fixedVariance K h t p)+b*C (fixedVariance K h t q) := by
    simpa [smul_eq_mul] using hC.2 hVp hVq ha hb hab
  have HI := fixedInfo_mix K h t hK hh hp hq a b ha hb hab
  have Hcost := H.trans HC
  unfold localObjective
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
    Finset.sum_add_distrib,← Finset.mul_sum]
  nlinarith [congrArg (fun x : ℝ => x*f t) hab]

omit [DecidableEq I] in
theorem localObjective_two_support (K : I → U → ℝ) (h : I → ℝ) (t : ℝ)
    (f C : ℝ → ℝ) (hK : ∀ i u,0≤K i u) (norm : ∀ i,∑ u,K i u=1)
    (hh : ∀ i,-1≤h i ∧ h i≤1)
    (hC : ConvexOn ℝ (Icc (0:ℝ) 1) C) (hMono : MonotoneOn C (Icc (0:ℝ) 1))
    (p : I → ℝ) (hp : p∈fibre h t) :
    ∃ q∈fibre h t, (positiveSupport q).card≤2 ∧
      localObjective K h t f C q≤localObjective K h t f C p :=
  exists_two_support_le h t _ (localObjective_concave K h t f C hK norm hh hC hMono) p hp

#print axioms ForgettingClassicalFixedChannel.weighted_centered_identity_positive
#print axioms ForgettingClassicalFixedChannel.perspective_mix_le
#print axioms ForgettingClassicalFixedChannel.fixedVariance_mix
#print axioms ForgettingClassicalFixedChannel.localObjective_concave
#print axioms ForgettingClassicalFixedChannel.localObjective_two_support
end
end ForgettingClassicalFixedChannel
