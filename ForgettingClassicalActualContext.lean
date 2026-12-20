module

public import ForgettingClassicalActualEndpoint

@[expose] public section

namespace ForgettingClassicalActualContext
open Finset Set
open ForgettingClassicalFinitePath ForgettingClassicalActualEndpoint
open ForgettingClassicalEndpointEnvelope
open scoped BigOperators
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S]
variable (π : S → ℝ) (P Q R : ForgettingClassicalFinitePath.K (S := S)) (y : S → ℝ)

def post (a c z : S) : ℝ :=
  bias (acz π P Q R a c z) (aczY π P Q R y a c z)

def ctxMass (c z : S) : ℝ := π c*π z
def centeredNumerator (c z : S) : ℝ :=
  ∑ a, acz π P Q R a c z*(post π P Q R y a c z-bias (π z) (zY π P y z))^2

def ctxVar (c z : S) : ℝ := bias (ctxMass π c z) (centeredNumerator π P Q R y c z)

theorem bias_unit {m k : ℝ} (hm : 0≤m) (hk : -m≤k ∧ k≤m) :
    bias m k ∈ Icc (-1:ℝ) 1 := by
  by_cases h : m=0
  · simp [bias,h]
  · have hpos : 0<m := lt_of_le_of_ne hm (Ne.symm h)
    exact ⟨(le_div_iff₀ hpos).mpr (by simpa using hk.1),
      (div_le_iff₀ hpos).mpr (by simpa using hk.2)⟩

omit [DecidableEq S] in
theorem actual_ctxVar_unit
    (hπ₀ : ∀ s,0≤π s) (hP₀ : ∀ s t,0≤P s t)
    (hQ₀ : ∀ s t,0≤Q s t) (hR₀ : ∀ s t,0≤R s t)
    (hP : rowOne P) (hQR : Q*R*P=reset π) (hPQ : P*Q*R=reset π)
    (hy : ∀ s,-1≤y s ∧ y s≤1) (c z : S) :
    ctxVar π P Q R y c z ∈ Icc (0:ℝ) 1 := by
  by_cases h : ctxMass π c z=0
  · simp [ctxVar,bias,h]
  let K := ctxMass π c z
  have hK : 0<K := lt_of_le_of_ne (mul_nonneg (hπ₀ c) (hπ₀ z)) (Ne.symm h)
  let p := fun a => acz π P Q R a c z/K
  let x := fun a => post π P Q R y a c z
  have hp (a : S) : 0≤p a :=
    div_nonneg (acz_nonneg π P Q R hπ₀ hP₀ hQ₀ hR₀ a c z) hK.le
  have hprob : ∑ a,p a=1 := by
    unfold p
    simp only [div_eq_mul_inv, ← Finset.sum_mul, cz_reset π P Q R hP hQR]
    exact div_self h
  have hx (a : S) : x a ∈ Icc (-1:ℝ) 1 :=
    bias_unit (acz_nonneg π P Q R hπ₀ hP₀ hQ₀ hR₀ a c z)
      (aczY_bounded π P Q R y hπ₀ hP₀ hQ₀ hR₀ hy a c z)
  have hmean : (∑ a,p a*x a)=bias (π z) (zY π P y z) := by
    have H := context_bias_is_terminal_bias π P Q R y hP hQR hPQ c z h
    rw [← H,cz_reset π P Q R hP hQR]
    unfold p x post bias
    calc
      _ = ∑ a,aczY π P Q R y a c z/K := by
        apply Finset.sum_congr rfl
        intro a _
        have H := bias_cancels (aczY_bounded π P Q R y hπ₀ hP₀ hQ₀ hR₀ hy a c z)
        calc
          _ = (acz π P Q R a c z * bias (acz π P Q R a c z)
            (aczY π P Q R y a c z))/K := by unfold bias; ring
          _ = _ := by rw [H]
      _ = _ := by simp only [div_eq_mul_inv, ← Finset.sum_mul]; rfl
  have he : ctxVar π P Q R y c z =
      (∑ a,p a*(x a)^2)-(∑ a,p a*x a)^2 := by
    unfold ctxVar centeredNumerator bias
    change (∑ a,acz π P Q R a c z*
      (x a-bias (π z) (zY π P y z))^2)/K = _
    rw [← hmean]
    rw [div_eq_mul_inv,Finset.sum_mul]
    let b := ∑ a,p a*x a
    calc
      _ = ∑ a,p a*(x a-b)^2 := by
        apply Finset.sum_congr rfl
        intro a _
        unfold p
        ring
      _ = ∑ a,(p a*(x a)^2-(2*b)*(p a*x a)+p a*b^2) := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
          ← Finset.sum_mul,hprob]
        change (∑ a,p a*(x a)^2)-2*b*b+1*b^2 = _
        ring
  rw [he]
  exact conditional_variance_unit p x hp hprob hx

omit [DecidableEq S] in
/-- Conditional variance weighted by its literal context probability
reassembles the centered joint-table numerator, also when mass is zero. -/
theorem ctx_weighted_variance
    (hπ₀ : ∀ s,0≤π s) (hP₀ : ∀ s t,0≤P s t)
    (hQ₀ : ∀ s t,0≤Q s t) (hR₀ : ∀ s t,0≤R s t)
    (hP : rowOne P) (hQR : Q*R*P=reset π) (c z : S) :
    ctxMass π c z*ctxVar π P Q R y c z=centeredNumerator π P Q R y c z := by
  by_cases h : ctxMass π c z=0
  · have hmass := cz_reset π P Q R hP hQR c z
    have hm : (∑ a,acz π P Q R a c z)=0 := hmass.trans h
    have hz (a : S) : acz π P Q R a c z=0 := by
      have hb : acz π P Q R a c z≤∑ a,acz π P Q R a c z :=
        Finset.single_le_sum (fun i _ => acz_nonneg π P Q R hπ₀ hP₀ hQ₀ hR₀ i c z)
          (Finset.mem_univ a)
      linarith [acz_nonneg π P Q R hπ₀ hP₀ hQ₀ hR₀ a c z]
    simp [h,centeredNumerator,hz]
  · unfold ctxVar bias
    field_simp [h]

def retention : ℝ :=
  ∑ a,π a*(bias (π a) (∑ c,∑ z,aczY π P Q R y a c z))^2

omit [DecidableEq S] in
/-- Paid-cut proof for the literal actual context weights and variances.
Only the separate local two-hop entropy inequality and convex envelope
properties are external here; no retention comparison is assumed. -/
theorem actual_reset_context_paid_cut
    (hπ₀ : ∀ s,0≤π s) (hπ : ∑ s,π s=1)
    (hP₀ : ∀ s t,0≤P s t) (hQ₀ : ∀ s t,0≤Q s t) (hR₀ : ∀ s t,0≤R s t)
    (hP : rowOne P) (hsP : invariant π P)
    (hQR : Q*R*P=reset π) (hPQ : P*Q*R=reset π)
    (hy : ∀ s,-1≤y s ∧ y s≤1) (hbal : ∑ s,π s*y s=0)
    (C : ℝ → ℝ) (hConv : ConvexOn ℝ (Icc (0:ℝ) 1) C)
    (hMono : MonotoneOn C (Icc (0:ℝ) 1))
    (L D : S × S → ℝ)
    (hLocal : ∀ c z,0<ctxMass π c z → 2*C (ctxVar π P Q R y c z)≤L (c,z)+D (c,z)) :
    2*C (retention π P Q R y)≤
      (∑ e,ctxMass π e.1 e.2*L e)+(∑ e,ctxMass π e.1 e.2*D e) := by
  let p := fun e : S × S => ctxMass π e.1 e.2
  let V := fun e : S × S => ctxVar π P Q R y e.1 e.2
  have hp (e : S × S) : 0≤p e := mul_nonneg (hπ₀ _) (hπ₀ _)
  have hsum : ∑ e,p e=1 := by
    rw [Fintype.sum_prod_type]
    simp only [p,ctxMass,← Finset.mul_sum,hπ,mul_one]
  have hV (e : S × S) : V e∈Icc (0:ℝ) 1 :=
    actual_ctxVar_unit π P Q R y hπ₀ hP₀ hQ₀ hR₀ hP hQR hPQ hy e.1 e.2
  have hret : retention π P Q R y≤∑ e,p e*V e := by
    have H := actual_endpoint_variance π P Q R y hπ₀ hπ hP₀ hQ₀ hR₀ hP hsP hQR hy hbal
    change retention π P Q R y≤_ at H
    rw [Fintype.sum_prod_type]
    simp only [p,V,ctx_weighted_variance π P Q R y hπ₀ hP₀ hQ₀ hR₀ hP hQR,
      centeredNumerator]
    calc
      _ ≤ ∑ a,∑ c,∑ z,acz π P Q R a c z*
        (post π P Q R y a c z-bias (π z) (zY π P y z))^2 := H
      _ = ∑ c,∑ a,∑ z,acz π P Q R a c z*
        (post π P Q R y a c z-bias (π z) (zY π P y z))^2 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
  have hunit : retention π P Q R y ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact Finset.sum_nonneg fun a _ => mul_nonneg (hπ₀ a) (sq_nonneg _)
    · calc
        _ ≤ ∑ e,p e*V e := hret
        _ ≤ ∑ e,p e*1 := Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hV e).2 (hp e)
        _ = 1 := by simpa using hsum
  exact paid_cut_of_contexts C hConv hMono p V L D hp hsum hV _ hunit hret
    (fun e he => hLocal e.1 e.2 he)

#print axioms ForgettingClassicalActualContext.actual_reset_context_paid_cut
#print axioms ForgettingClassicalActualContext.actual_ctxVar_unit
#print axioms ForgettingClassicalActualContext.ctx_weighted_variance
end
end ForgettingClassicalActualContext

