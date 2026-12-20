module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Submodule.LinearMap

@[expose] public section

open scoped BigOperators

namespace ForgettingQuantum
namespace SpectralMomentProof

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

theorem weighted_test_sum {J : Type*} (S : Finset J)
    (pair : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ρ : V) (E : J → V) (w : J → ℝ) :
    (∑ j ∈ S, w j * pair ρ (E j)) = pair ρ (∑ j ∈ S, w j • E j) := by
  simp only [map_sum,map_smul,smul_eq_mul]

theorem test_sum {J : Type*} (S : Finset J)
    (pair : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ρ : V) (E : J → V) :
    (∑ j ∈ S, pair ρ (E j)) = pair ρ (∑ j ∈ S, E j) := by
  rw [map_sum]

theorem weighted_state_sum {I : Type*} (T : Finset I)
    (pair : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ρ : I → V) (E : V) (w : I → ℝ) :
    (∑ i ∈ T, w i * pair (ρ i) E) = pair (∑ i ∈ T, w i • ρ i) E := by
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem calibrated_spectral_tests {I J : Type*} (T : Finset I) (S : Finset J)
    (pair : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Q : V →ₗ[ℝ] V)
    (ρ : I → V) (E : J → V) (α : I → ℝ) (ell : J → ℝ)
    (unit B B2 τstate : V) (t : I → ℝ) (v : ℝ)
    (hE : (∑ j ∈ S, E j) = unit) (hB : (∑ j ∈ S, ell j • E j) = B)
    (hB2 : (∑ j ∈ S, (ell j)^2 • E j) = B2)
    (hQunit : Q unit = unit) (hQB : Q B = 0)
    (hρ : ∀ i ∈ T, pair (ρ i) unit = 1)
    (hT : ∀ i ∈ T, pair (ρ i) B = t i)
    (hTP : ∀ Y, pair (Q Y) unit = pair Y unit)
    (hAvg : (∑ i ∈ T, α i • ρ i) = τstate)
    (hFixed : Q τstate = τstate)
    (hv : pair τstate B2 = v)
    (hvQ : pair τstate (Q B2) = v) :
    let p := fun i j => pair (ρ i) (E j)
    let q := fun i j => pair (Q (ρ i)) (Q (E j))
    (∀ i ∈ T, (∑ j ∈ S, p i j) = 1) ∧
    (∀ i ∈ T, (∑ j ∈ S, q i j) = 1) ∧
    (∀ i ∈ T, (∑ j ∈ S, p i j * ell j) = t i) ∧
    (∀ i ∈ T, (∑ j ∈ S, q i j * ell j) = 0) ∧
    ((∑ i ∈ T, α i*(∑ j ∈ S, p i j*(ell j)^2)) = v) ∧
    ((∑ i ∈ T, α i*(∑ j ∈ S, q i j*(ell j)^2)) = v) := by
  dsimp only
  have hQsum : (∑ j ∈ S, Q (E j)) = unit := by
    rw [← map_sum,hE,hQunit]
  have hQone : (∑ j ∈ S, ell j • Q (E j)) = 0 := by
    simp_rw [← map_smul]
    rw [← map_sum,hB,hQB]
  have hQtwo : (∑ j ∈ S, (ell j)^2 • Q (E j)) = Q B2 := by
    simp_rw [← map_smul]
    rw [← map_sum,hB2]
  have hQavg : (∑ i ∈ T, α i • Q (ρ i)) = τstate := by
    simp_rw [← map_smul]
    rw [← map_sum,hAvg,hFixed]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [test_sum S pair,hE,hρ i hi]
  · intro i hi
    rw [test_sum S pair,hQsum,hTP,hρ i hi]
  · intro i hi
    simp_rw [mul_comm (pair (ρ i) _),weighted_test_sum S pair,hB,hT i hi]
  · intro i hi
    simp_rw [mul_comm (pair (Q (ρ i)) _),weighted_test_sum S pair,hQone,map_zero]
  · have hi (i : I) :
        (∑ j ∈ S, pair (ρ i) (E j)*(ell j)^2) = pair (ρ i) B2 := by
      simp_rw [mul_comm (pair (ρ i) _),weighted_test_sum S pair,hB2]
    simp_rw [hi,weighted_state_sum T pair,hAvg,hv]
  · have hi (i : I) :
        (∑ j ∈ S, pair (Q (ρ i)) (Q (E j))*(ell j)^2) = pair (Q (ρ i)) (Q B2) := by
      simp_rw [mul_comm (pair (Q (ρ i)) _),weighted_test_sum S pair,hQtwo]
    simp_rw [hi,weighted_state_sum T pair,hQavg,hvQ]

#print axioms weighted_test_sum
#print axioms weighted_state_sum
#print axioms calibrated_spectral_tests

end SpectralMomentProof
end ForgettingQuantum
