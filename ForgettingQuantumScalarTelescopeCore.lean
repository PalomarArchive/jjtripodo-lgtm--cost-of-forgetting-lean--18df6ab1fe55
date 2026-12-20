module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Ring
meta import Lean.Elab.Tactic.Omega

@[expose] public section
open scoped BigOperators

namespace ForgettingQuantum.ProcessTelescopeProof

theorem sum_difference (g : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range m, (g (i+1)-g i)) = g m-g 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih]
    ring

theorem reflected_two_cut_telescope (g : ℕ → ℝ) (m : ℕ) (C : ℝ)
    (h : ∀ j k : ℕ, k+j+1=m → 2*C ≤
      (g (j+1)-g j)+(g (k+1)-g k)) :
    (m:ℝ)*C ≤ g m-g 0 := by
  let d := fun n => g (n+1)-g n
  have hc (j : ℕ) (hj : j ∈ Finset.range m) : 2*C ≤ d j+d (m-1-j) := by
    have hj' := Finset.mem_range.mp hj
    exact h j (m-1-j) (by omega)
  have hh := Finset.sum_le_sum hc
  rw [Finset.sum_add_distrib,Finset.sum_range_reflect d m] at hh
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  have hs : (∑ i ∈ Finset.range m, d i)=g m-g 0 := sum_difference g m
  rw [hs] at hh
  linarith only [hh]

#print axioms sum_difference
#print axioms reflected_two_cut_telescope

end ForgettingQuantum.ProcessTelescopeProof
