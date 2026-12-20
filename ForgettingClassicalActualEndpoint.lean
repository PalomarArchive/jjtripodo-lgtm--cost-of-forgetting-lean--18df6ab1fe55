module

public import ForgettingClassicalEndpointEnvelope

@[expose] public section

namespace ForgettingClassicalActualEndpoint
open Finset
open ForgettingClassicalFinitePath
open ForgettingClassicalEndpointJensen
open scoped BigOperators
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S]
variable (π : S → ℝ) (P Q R : ForgettingClassicalFinitePath.K (S := S))
variable (y : S → ℝ)

/-- Marginal weight and signed weighted moment on the actual A,C,Z table. -/
def acz (a c z : S) : ℝ := ∑ x, ∑ b, path π P Q R c a x b z
def aczY (a c z : S) : ℝ := ∑ x, ∑ b, path π P Q R c a x b z*y b
def zY (z : S) : ℝ := ∑ b, π b*P b z*y b

/-- A null stratum needs no arbitrary conditional distribution. -/
def bias (mass moment : ℝ) : ℝ := moment/mass

theorem bias_cancels {p n : ℝ} (hb : -p≤n ∧ n≤p) : p*bias p n=n := by
  by_cases h : p=0
  · have hn : n=0 := by linarith [hb.1,hb.2]
    simp [h,hn]
  · unfold bias
    field_simp [h]

omit [DecidableEq S] in
theorem bounded_signed_sum (p x : S → ℝ)
    (hp : ∀ s,0≤p s) (hx : ∀ s,-1≤x s ∧ x s≤1) :
    -(∑ s,p s) ≤ ∑ s,p s*x s ∧ (∑ s,p s*x s)≤∑ s,p s := by
  constructor
  · rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    nlinarith [mul_le_mul_of_nonneg_left (hx i).1 (hp i)]
  · apply Finset.sum_le_sum
    intro i _
    simpa using mul_le_mul_of_nonneg_left (hx i).2 (hp i)

section
variable (hπ₀ : ∀ s,0≤π s) (hP₀ : ∀ s t,0≤P s t)
  (hQ₀ : ∀ s t,0≤Q s t) (hR₀ : ∀ s t,0≤R s t)
include hπ₀ hP₀ hQ₀ hR₀
omit [DecidableEq S] in
theorem acz_nonneg (a c z : S) : 0≤acz π P Q R a c z :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun b _ =>
    path_nonneg hπ₀ hP₀ hQ₀ hR₀ c a x b z

omit [DecidableEq S] in
theorem aczY_bounded (hy : ∀ s,-1≤y s ∧ y s≤1) (a c z : S) :
    -acz π P Q R a c z≤aczY π P Q R y a c z ∧
      aczY π P Q R y a c z≤acz π P Q R a c z := by
  unfold acz aczY
  constructor
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun x _ =>
      (bounded_signed_sum (fun b => path π P Q R c a x b z) y
        (fun b => path_nonneg hπ₀ hP₀ hQ₀ hR₀ c a x b z) hy).1
  · exact Finset.sum_le_sum fun x _ =>
      (bounded_signed_sum (fun b => path π P Q R c a x b z) y
        (fun b => path_nonneg hπ₀ hP₀ hQ₀ hR₀ c a x b z) hy).2
end

omit [DecidableEq S] in
theorem zY_bounded (hπ₀ : ∀ s,0≤π s) (hP₀ : ∀ s t,0≤P s t)
    (hsP : invariant π P) (hy : ∀ s,-1≤y s ∧ y s≤1) (z : S) :
    -π z ≤ zY π P y z ∧ zY π P y z≤π z := by
  have H := bounded_signed_sum (fun b => π b*P b z) y
    (fun b => mul_nonneg (hπ₀ b) (hP₀ b z)) hy
  simpa [zY,hsP z] using H

omit [DecidableEq S] in
theorem az_reset (hsP : invariant π P) (hQR : Q*R*P=reset π) (a z : S) :
    (∑ c,acz π P Q R a c z)=π a*π z := by
  simp only [acz,joint_reset_AC_Z π P Q R hQR,← Finset.sum_mul,hsP a]

omit [DecidableEq S] in
theorem cz_reset (hP : rowOne P) (hQR : Q*R*P=reset π) (c z : S) :
    (∑ a,acz π P Q R a c z)=π c*π z := by
  simp only [acz,joint_reset_AC_Z π P Q R hQR,← Finset.sum_mul,← Finset.mul_sum,hP c,mul_one]

omit [DecidableEq S] in
theorem cz_moment_reset (hPQ : P*Q*R=reset π) (c z : S) :
    (∑ a,aczY π P Q R y a c z)=π c*zY π P y z := by
  unfold aczY zY
  calc
    _ = ∑ a,∑ b,∑ x, path π P Q R c a x b z*y b :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ b,∑ a,∑ x,path π P Q R c a x b z*y b := Finset.sum_comm
    _ = ∑ b, (π c*(π b*P b z))*y b := by
      simp only [← Finset.sum_mul,joint_reset_BZ_C π P Q R hPQ]
    _ = _ := by simp only [mul_assoc,Finset.mul_sum]

omit [DecidableEq S] in
theorem zY_balanced (hP : rowOne P) (hy : ∑ b,π b*y b=0) :
    (∑ z,zY π P y z)=0 := by
  unfold zY
  rw [Finset.sum_comm]
  change (∀ b : S, ∑ z, P b z = 1) at hP
  simp only [← Finset.sum_mul,← Finset.mul_sum,hP,mul_one]
  exact hy

omit [DecidableEq S] in
/-- The context correction bias is genuinely E[Y|C,Z] as well as E[Y|Z],
on every nonzero context. The multiplied identity is valid on ALL
contexts, including zero-mass contexts. -/
theorem context_bias_is_terminal_bias (hP : rowOne P)
    (hQR : Q*R*P=reset π) (hPQ : P*Q*R=reset π)
    (c z : S) (hcz : π c*π z ≠ 0) :
    bias (∑ a,acz π P Q R a c z) (∑ a,aczY π P Q R y a c z) =
      bias (π z) (zY π P y z) := by
  rw [cz_reset π P Q R hP hQR,cz_moment_reset π P Q R y hPQ]
  unfold bias
  have hc : π c≠0 := fun h => hcz (by simp [h])
  have hz : π z≠0 := fun h => hcz (by simp [h])
  field_simp [hc,hz]

omit [DecidableEq S] in
/-- Exact finite counterpart of E W >= E F² for the actual reset path.
The theorem uses the literal π,P,Q,R matrix factorization; when Q=P^i
and R=P^(m−1−i), both reset products follow from one P^m hypothesis. -/
theorem actual_endpoint_variance
    (hπ₀ : ∀ s,0≤π s) (hπ : ∑ s,π s=1)
    (hP₀ : ∀ s t,0≤P s t) (hQ₀ : ∀ s t,0≤Q s t) (hR₀ : ∀ s t,0≤R s t)
    (hP : rowOne P) (hsP : invariant π P)
    (hQR : Q*R*P=reset π) (hy : ∀ s,-1≤y s ∧ y s≤1) (hbal : ∑ s,π s*y s=0) :
    let β := fun z => bias (π z) (zY π P y z)
    let Fctx := fun a c z => bias (acz π P Q R a c z) (aczY π P Q R y a c z)
    let F := fun a => bias (π a) (∑ c,∑ z,aczY π P Q R y a c z)
    (∑ a,π a*(F a)^2) ≤ ∑ a,∑ c,∑ z,acz π P Q R a c z*(Fctx a c z-β z)^2 := by
  dsimp only
  apply endpoint_variance_bound (acz π P Q R) π π
  · exact acz_nonneg π P Q R hπ₀ hP₀ hQ₀ hR₀
  · intro a
    rw [Finset.sum_comm]
    simp only [az_reset π P Q R hsP hQR,← Finset.mul_sum,hπ,mul_one]
  · exact az_reset π P Q R hsP hQR
  · simp_rw [bias_cancels (zY_bounded π P y hπ₀ hP₀ hsP hy _)]
    exact zY_balanced π P y hP hbal
  · intro a
    simp_rw [bias_cancels (aczY_bounded π P Q R y hπ₀ hP₀ hQ₀ hR₀ hy a _ _)]
    apply (bias_cancels _).symm
    have hmass : (∑ c,∑ z,acz π P Q R a c z)=π a := by
      rw [Finset.sum_comm]
      simp only [az_reset π P Q R hsP hQR,← Finset.mul_sum,hπ,mul_one]
    constructor
    · rw [← hmass,← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro c _
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun z _ => (aczY_bounded π P Q R y hπ₀ hP₀ hQ₀ hR₀ hy a c z).1
    · rw [← hmass]
      exact Finset.sum_le_sum fun c _ =>
        Finset.sum_le_sum fun z _ => (aczY_bounded π P Q R y hπ₀ hP₀ hQ₀ hR₀ hy a c z).2

#print axioms ForgettingClassicalActualEndpoint.context_bias_is_terminal_bias
#print axioms ForgettingClassicalActualEndpoint.actual_endpoint_variance
end
end ForgettingClassicalActualEndpoint
