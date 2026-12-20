module

public import CostOfForgettingDefs

public import Mathlib.Algebra.Module.LinearMap.Basic

@[expose] public section
namespace ForgettingQuantum

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]


theorem replay_add (L : V →ₗ[R] V) (j k : ℕ) (A : V) :
    replay L (j+k) A = replay L j (replay L k A) := by
  induction j with
  | zero => simp only [Nat.zero_add, replay, LinearMap.id_apply]
  | succ j ih =>
    rw [Nat.succ_add]
    change L (replay L (j+k) A) = L (replay L j (replay L k A))
    exact congrArg L ih

theorem replay_adjoint (L Q : V →ₗ[R] V) (P : V → V → R)
    (hAdj : ∀ A B : V, P (L A) B = P A (Q B))
    (m : ℕ) (A B : V) : P (replay L m A) B = P A (replay Q m B) := by
  induction m generalizing B with
  | zero => rfl
  | succ m ih =>
    calc
      P (replay L (m+1) A) B = P (replay L m A) (Q B) := hAdj _ _
      _ = P A (replay Q m (Q B)) := ih (Q B)
      _ = P A (replay Q (m+1) B) :=
        congrArg (P A) (replay_add Q m 1 B).symm

/-- Replacement algebra leaf; this supporting restatement is not a claim of identical old bytes. -/
theorem opposite_charge_cancel (L : V →ₗ[R] V) (P : V → V → R)
    (hzero : ∀ B, P 0 B = 0) (j k : ℕ) (A B : V)
    (hreset : replay L (j+k) A = 0) :
    P (replay L j (replay L k A)) B = 0 := by
  rw [← replay_add, hreset, hzero]

theorem two_cut_signal (L Q : V →ₗ[R] V) (P : V → V → R)
    (hAdj : ∀ A B : V, P (L A) B = P A (Q B))
    (j k : ℕ) (A B : V) :
    P (replay L j (replay L k A)) B = P A (replay Q (j+k) B) := by
  rw [← replay_add, replay_adjoint L Q P hAdj]

#print axioms replay_add
#print axioms replay_adjoint
#print axioms opposite_charge_cancel
#print axioms two_cut_signal

end ForgettingQuantum
