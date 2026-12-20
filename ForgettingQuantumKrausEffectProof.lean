module

public import PlatypusSpectralEffects
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

open Matrix Set
open scoped Matrix BigOperators

namespace ForgettingQuantum
namespace KrausEffectProof
open PlatypusSpectralEffects

theorem quad_eq_dotProduct {N : Type*} [Fintype N]
    (A : Matrix N N ℂ) (v : N → ℂ) : quad A v = star v ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.dot_mulVec_eq_sum_sum, quad, Finset.sum_comm]
  rfl

theorem quad_kraus {N M : Type*} [Fintype N] [Fintype M]
    (A : Matrix M M ℂ) (K : Matrix M N ℂ) (v : N → ℂ) :
    quad (Kᴴ*A*K) v = quad A (K *ᵥ v) := by
  simp only [quad_eq_dotProduct, Matrix.star_mulVec, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]

theorem quad_sum {N K : Type*} [Fintype N] [Fintype K]
    (A : K → Matrix N N ℂ) (v : N → ℂ) : quad (∑ a, A a) v = ∑ a, quad (A a) v := by
  simp only [quad, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ i, ∑ a, ∑ j, star (v i) * A a i j * v j :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

theorem quad_one {N : Type*} [Fintype N] [DecidableEq N] (v : N → ℂ) :
    (quad (1 : Matrix N N ℂ) v).re = sqNorm v := by
  rw [quad_eq_dotProduct, Matrix.one_mulVec, dotProduct, Complex.re_sum, sqNorm]
  apply Finset.sum_congr rfl
  intro i _
  change ((starRingEnd ℂ) (v i) * v i).re = Complex.normSq (v i)
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]

theorem kraus_effect {N M K : Type*} [Fintype N] [DecidableEq N]
    [Fintype M] [DecidableEq M] [Fintype K]
    (F : K → Matrix M N ℂ) (hTP : (∑ a, (F a)ᴴ * F a) = 1)
    {P : Matrix M M ℂ} (hP : Effect P) : Effect (∑ a, (F a)ᴴ * P * F a) := by
  intro v
  rw [quad_sum, Complex.re_sum]
  simp_rw [quad_kraus]
  constructor
  · exact Finset.sum_nonneg (fun a _ => (hP (F a *ᵥ v)).1)
  · have hnorm : (∑ a, sqNorm (F a *ᵥ v)) = sqNorm v := by
      simp_rw [← quad_one]
      have hu (a : K) : quad (1 : Matrix M M ℂ) (F a *ᵥ v) =
          quad ((F a)ᴴ*F a) v := by
        rw [← quad_kraus, Matrix.mul_one]
      simp_rw [hu, ← Complex.re_sum, ← quad_sum, hTP]
    rw [← hnorm]
    exact Finset.sum_le_sum (fun a _ => (hP (F a *ᵥ v)).2)

theorem kraus_pairing {N M K : Type*} [Fintype N] [Fintype M] [Fintype K]
    (F : K → Matrix M N ℂ) (A : Matrix N N ℂ) (P : Matrix M M ℂ) :
    pairing A (∑ a, (F a)ᴴ*P*F a) = pairing (∑ a, F a*A*(F a)ᴴ) P := by
  change (Matrix.trace (A*(∑ a, (F a)ᴴ*P*F a))).re =
    (Matrix.trace ((∑ a, F a*A*(F a)ᴴ)*P)).re
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  calc
    _ = Matrix.trace ((A*((F a)ᴴ*P))*F a) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (F a*(A*((F a)ᴴ*P))) := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

#print axioms quad_eq_dotProduct
#print axioms quad_kraus
#print axioms quad_sum
#print axioms quad_one
#print axioms kraus_effect
#print axioms kraus_pairing

end KrausEffectProof
end ForgettingQuantum
