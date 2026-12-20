module

public import CostOfForgettingDefs

public import ForgettingClassicalActualContext
public import ForgettingClassicalConditionalContext

@[expose] public section

namespace ForgettingClassicalRetentionIndex
open Matrix Finset
open ForgettingClassicalFinitePath ForgettingClassicalActualEndpoint ForgettingClassicalActualContext
open scoped BigOperators
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S]



omit [DecidableEq S] in
theorem actual_ACZ_moment_sum (π : S → ℝ)
    (P Q R : ForgettingClassicalFinitePath.K (S := S)) (y : S → ℝ)
    (hP : rowOne P) (hsP : invariant π P) (a : S) :
    (∑ c,∑ z,aczY π P Q R y a c z) = π a*outputMean (Q*R) y a := by
  have hInner (c : S) :
      (∑ z,aczY π P Q R y a c z) = (π c*P c a)*outputMean (Q*R) y a := by
    unfold aczY
    calc
      _ = ∑ x,∑ z,∑ b,path π P Q R c a x b z*y b := Finset.sum_comm
      _ = ∑ x,∑ b,∑ z,path π P Q R c a x b z*y b :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ b,∑ x,∑ z,path π P Q R c a x b z*y b := Finset.sum_comm
      _ = _ := by
        have hlast (x b : S) : (∑ z, path π P Q R c a x b z * y b) =
            π c * P c a * Q a x * R x b * y b := by
          calc
            _ = ∑ z, (π c * P c a * Q a x * R x b * y b) * P b z := by
              apply Finset.sum_congr rfl
              intro z _
              unfold path
              ring
            _ = _ := by rw [← Finset.mul_sum, hP b, mul_one]
        simp_rw [hlast]
        unfold outputMean
        simp only [Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro x _
        ring
  simp only [hInner,← Finset.sum_mul,hsP a]

/-- The retention is one stationary P^(m−1) signal across every choice of
two-cut index, including zero stationary masses: the final π weight
vanishes there and there is no unsupported conditional division. -/
theorem actual_retention_independent_of_cut (π : S → ℝ)
    (P : ForgettingClassicalFinitePath.K (S := S)) (m i : ℕ) (hi : i<m)
    (y : S → ℝ) (hP : rowOne P) (hsP : invariant π P) :
    retention π P (P^i) (P^(m-1-i)) y=canonicalRetention π P m y := by
  unfold retention canonicalRetention
  have hpow : P^i*P^(m-1-i)=P^(m-1) := by rw [← pow_add]; congr 1; omega
  apply Finset.sum_congr rfl
  intro a _
  rw [actual_ACZ_moment_sum π P _ _ y hP hsP a,hpow]
  by_cases ha : π a=0
  · simp [ha]
  · unfold bias
    field_simp [ha]

#print axioms ForgettingClassicalRetentionIndex.actual_ACZ_moment_sum
#print axioms ForgettingClassicalRetentionIndex.actual_retention_independent_of_cut
end
end ForgettingClassicalRetentionIndex
