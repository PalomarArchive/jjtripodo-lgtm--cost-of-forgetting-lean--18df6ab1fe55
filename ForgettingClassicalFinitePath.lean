module

public import CostOfForgettingDefs

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! The exact finite five-point stationary reset path, with denominator-free
screening certificates. Source staged only. The conversion of these
certificates into PFR measure-valued CondIndepFun is a separate step. -/
@[expose] public section

namespace ForgettingClassicalFinitePath
open Finset Matrix
open scoped BigOperators
noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S]


omit [DecidableEq S] in
theorem rowOne_mul {P Q : K (S := S)} (hP : rowOne P) (hQ : rowOne Q) : rowOne (P*Q) := by
  intro x
  calc
    (∑ y, (P*Q) x y) = ∑ j, P x j * (∑ y, Q j y) := by
      simp only [Matrix.mul_apply,Finset.mul_sum]
      exact Finset.sum_comm
    _ = 1 := by
      unfold rowOne at hP hQ
      simp only [hQ, mul_one]
      exact hP x

omit [DecidableEq S] in
theorem invariant_mul {π : S → ℝ} {P Q : K (S := S)}
    (hP : invariant π P) (hQ : invariant π Q) : invariant π (P*Q) := by
  intro y
  calc
    (∑ x, π x*(P*Q) x y) = ∑ j, (∑ x, π x*P x j)*Q j y := by
      simp only [Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc]
      exact Finset.sum_comm
    _ = π y := by
      unfold invariant at hP hQ
      simp only [hP]
      exact hQ y

theorem rowOne_pow {P : K (S := S)} (hP : rowOne P) (n : ℕ) : rowOne (P^n) := by
  induction n with
  | zero => intro x; simp [Matrix.one_apply]
  | succ n h => rw [pow_succ]; exact rowOne_mul h hP

theorem invariant_pow {π : S → ℝ} {P : K (S := S)} (hP : invariant π P) (n : ℕ) :
    invariant π (P^n) := by
  induction n with
  | zero =>
    intro y
    simp [Matrix.one_apply,mul_ite]
  | succ n h => rw [pow_succ]; exact invariant_mul h hP

def path (π : S → ℝ) (P Q R : K (S := S)) (c a x b z : S) : ℝ :=
  π c * P c a * Q a x * R x b * P b z

omit [Fintype S] [DecidableEq S] in
theorem path_nonneg {π : S → ℝ} {P Q R : K (S := S)}
    (hπ : ∀ s, 0≤π s) (hP : ∀ s t, 0≤P s t)
    (hQ : ∀ s t, 0≤Q s t) (hR : ∀ s t, 0≤R s t)
    (c a x b z : S) : 0≤path π P Q R c a x b z := by
  unfold path
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hπ c) (hP c a))
    (hQ a x)) (hR x b)) (hP b z)

omit [DecidableEq S] in
theorem path_total (π : S → ℝ) (P Q R : K (S := S)) (hπ : ∑ s, π s=1)
    (hP : rowOne P) (hQ : rowOne Q) (hR : rowOne R) :
    (∑ c, ∑ a, ∑ x, ∑ b, ∑ z, path π P Q R c a x b z)=1 := by
  unfold rowOne at hP hQ hR
  simp only [path,← Finset.mul_sum,hP,hQ,hR,mul_one,hπ]

omit [DecidableEq S] in
theorem screen_M_C_given_A (π : S → ℝ) (P Q R : K (S := S)) (hP : rowOne P)
    (hR : rowOne R) (c a x : S) :
    (∑ b,∑ z,path π P Q R c a x b z) = (π c*P c a)*Q a x := by
  unfold rowOne at hP hR
  simp only [path,← Finset.mul_sum,hP,hR,mul_one]

omit [DecidableEq S] in
theorem screen_M_Z_given_B (π : S → ℝ) (P Q R : K (S := S))
    (hP : invariant π P) (hQ : invariant π Q) (x b z : S) :
    (∑ a,∑ c,path π P Q R c a x b z) = (π x*R x b)*P b z := by
  unfold invariant at hP hQ
  simp only [path,← Finset.sum_mul,hP,hQ]

omit [DecidableEq S] in
theorem joint_reset_AC_Z (π : S → ℝ) (P Q R : K (S := S))
    (h : Q*R*P=reset π) (c a z : S) :
    (∑ x,∑ b,path π P Q R c a x b z) = (π c*P c a)*π z := by
  have hx := congrArg (fun M : K (S := S) => M a z) h
  rw [Matrix.mul_assoc] at hx
  simp only [Matrix.mul_apply,reset] at hx
  rw [← hx,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [path]
  ring

omit [DecidableEq S] in
theorem joint_reset_BZ_C (π : S → ℝ) (P Q R : K (S := S))
    (h : P*Q*R=reset π) (c b z : S) :
    (∑ a,∑ x,path π P Q R c a x b z) = π c*(π b*P b z) := by
  have hx := congrArg (fun M : K (S := S) => M c b) h
  rw [Matrix.mul_assoc] at hx
  simp only [Matrix.mul_apply,reset] at hx
  rw [← hx,← mul_assoc,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_assoc,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  simp only [path]
  ring

omit [DecidableEq S] in
theorem screen_A_Z_given_MC (π : S → ℝ) (P Q R : K (S := S)) (c a x z : S) :
    (∑ b,path π P Q R c a x b z) = (π c*P c a*Q a x)*(R*P) x z := by
  rw [Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [path]
  ring

omit [DecidableEq S] in
theorem screen_B_C_given_MZ (π : S → ℝ) (P Q R : K (S := S)) (c x b z : S) :
    (∑ a,path π P Q R c a x b z) = (π c*(P*Q) c x)*(R x b*P b z) := by
  rw [Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [path]
  ring

omit [DecidableEq S] in
/-- After both endpoints C,Z are fixed, the A-side and B/readout side
still factor when M is specified. No deterministic model of M. -/
theorem screen_A_Y_given_MCZ {T : Type*} [DecidableEq T] (Y : S → T)
    (π : S → ℝ) (P Q R : K (S := S)) (c a x z : S) (y : T) :
    (∑ b ∈ Finset.univ.filter (fun b => Y b=y), path π P Q R c a x b z) =
      (π c*P c a*Q a x)*(∑ b ∈ Finset.univ.filter (fun b => Y b=y), R x b*P b z) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [path]
  ring

/-- Both reset blocks in the six exact screening certificates follow
from one full-reset hypothesis, by the appropriate matrix power identity. -/
theorem reset_products {π : S → ℝ} {P : K (S := S)} {m i : ℕ} (hi : i<m)
    (hreset : P^m=reset π) :
    P^i*P^(m-1-i)*P=reset π ∧ P*P^i*P^(m-1-i)=reset π := by
  have hsum : i+(m-1-i)+1=m := by omega
  constructor
  · rw [← pow_add,← pow_succ,hsum,hreset]
  · calc
      P*P^i*P^(m-1-i) = P^i*P^(m-1-i)*P := by
        calc
          P*P^i*P^(m-1-i) = P^(i+1+(m-1-i)) := by rw [pow_add,pow_succ']
          _ = P^(i+(m-1-i)+1) := by congr 1; omega
          _ = P^i*P^(m-1-i)*P := by rw [pow_succ,pow_add]
      _ = reset π := by rw [← pow_add,← pow_succ,hsum,hreset]

theorem power_nonneg {P : K (S := S)} (hP : ∀ i j,0≤P i j) (n : ℕ) (i j : S) :
    0≤(P^n) i j := by
  induction n generalizing i j with
  | zero => by_cases h : i=j <;> simp [h]
  | succ n hn =>
    rw [pow_succ,Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hn i k) (hP k j))

/-- An actual π,P,i path has normalized mass and all six required
factorized marginal laws. All conditional equalities are multiplication
identities on the resulting table and cover coincident endpoints. -/
theorem stationary_reset_path_certificate
    (π : S → ℝ) (P : K (S := S)) (m i : ℕ) (hi : i<m)
    (hπ₀ : ∀ s,0≤π s) (hπ : ∑ s,π s=1) (hP₀ : ∀ s t,0≤P s t)
    (hP : rowOne P) (hstat : invariant π P)
    (hreset : P^m=reset π) :
    let Q : K (S := S) := P^i
    let R : K (S := S) := P^(m-1-i)
    let W := path π P Q R
    (∀ c a x b z,0≤W c a x b z) ∧ (∑ c,∑ a,∑ x,∑ b,∑ z,W c a x b z)=1 ∧
    (∀ c a x, (∑ b,∑ z,W c a x b z)=(π c*P c a)*Q a x) ∧
    (∀ x b z, (∑ a,∑ c,W c a x b z)=(π x*R x b)*P b z) ∧
    (∀ c a z, (∑ x,∑ b,W c a x b z)=(π c*P c a)*π z) ∧
    (∀ c b z, (∑ a,∑ x,W c a x b z)=π c*(π b*P b z)) ∧
    (∀ c a x z, (∑ b,W c a x b z)=(π c*P c a*Q a x)*(R*P) x z) ∧
    (∀ c x b z, (∑ a,W c a x b z)=(π c*(P*Q) c x)*(R x b*P b z)) := by
  obtain ⟨hQR,hPQ⟩ := reset_products hi hreset
  refine ⟨path_nonneg hπ₀ hP₀ (power_nonneg hP₀ i) (power_nonneg hP₀ (m-1-i)),
    path_total _ _ _ _ hπ hP (rowOne_pow hP i) (rowOne_pow hP (m-1-i)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact screen_M_C_given_A _ _ _ _ hP (rowOne_pow hP _)
  · exact screen_M_Z_given_B _ _ _ _ hstat (invariant_pow hstat _)
  · exact joint_reset_AC_Z _ _ _ _ hQR
  · exact joint_reset_BZ_C _ _ _ _ hPQ
  · exact screen_A_Z_given_MC _ _ _ _
  · exact screen_B_C_given_MZ _ _ _ _

/-- Symmetric factorization test for a finite conditional table. This
form also treats zero-mass strata without any division. -/
theorem factor_cross_identity {A B : Type*} [Fintype A] [Fintype B]
    (f : A → ℝ) (g : B → ℝ) (a : A) (b : B) :
    f a*g b*(∑ i,∑ j, f i*g j) =
      (∑ j, f a*g j)*(∑ i, f i*g b) := by
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  ring

/-- Weighted quadratic Jensen certificate: a finite expectation of squares
minus the square of the expectation is the nonnegative centered energy. -/
theorem weighted_square_jensen {A : Type*} [Fintype A] (p x : A → ℝ)
    (hp : ∀ a,0≤p a) (hprob : ∑ a,p a=1) :
    (∑ a,p a*x a)^2 ≤ ∑ a,p a*(x a)^2 := by
  let m := ∑ a,p a*x a
  have h0 : 0 ≤ ∑ a,p a*(x a-m)^2 := Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
  have hE : (∑ a,p a*(x a-m)^2) = (∑ a,p a*(x a)^2)-m^2 := by
    calc
      _ = ∑ a, (p a*(x a)^2 - (2*m)*(p a*x a) + p a*m^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,hprob]
        change (∑ a,p a*(x a)^2) - 2*m*m + 1*m^2 = _
        ring
  rw [hE] at h0
  exact sub_nonneg.mp h0

#print axioms ForgettingClassicalFinitePath.stationary_reset_path_certificate
#print axioms ForgettingClassicalFinitePath.reset_products
#print axioms ForgettingClassicalFinitePath.screen_A_Y_given_MCZ
#print axioms ForgettingClassicalFinitePath.factor_cross_identity
#print axioms ForgettingClassicalFinitePath.weighted_square_jensen
end
end ForgettingClassicalFinitePath
