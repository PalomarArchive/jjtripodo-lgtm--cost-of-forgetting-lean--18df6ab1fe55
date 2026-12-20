module

public import ForgettingQuantumKrausGramProof
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

open scoped Matrix MatrixOrder ComplexOrder BigOperators

namespace ForgettingQuantum
namespace KrausGramProof

theorem psd_factor {N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix N N ℂ) (hA : A.PosSemidef) : ∃ S : Matrix N N ℂ, A = S*Sᴴ := by
  have hs : (CFC.sqrt A).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hH : (CFC.sqrt A)ᴴ = CFC.sqrt A := hs.isHermitian
  exact ⟨CFC.sqrt A, by rw [hH, CFC.sqrt_mul_sqrt_self A hA.nonneg]⟩

theorem kraus_support_actual {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K]
    (F : K → Matrix N N ℂ) (ρ E : Matrix N N ℂ)
    (hρ : ρ.PosSemidef) (hE : E.PosSemidef)
    (htp : (∑ a, (F a)ᴴ*F a) = 1)
    (hq : (Matrix.trace ((∑ a, F a*ρ*(F a)ᴴ) *
        (∑ b, F b*E*(F b)ᴴ))).re = 0) : (Matrix.trace (ρ*E)).re = 0 := by
  obtain ⟨B, rfl⟩ := psd_factor ρ hρ
  obtain ⟨A, rfl⟩ := psd_factor E hE
  exact factored_support F A B htp hq

theorem kraus_trace_nonnegative {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K]
    (F : K → Matrix N N ℂ) (ρ E : Matrix N N ℂ)
    (hρ : ρ.PosSemidef) (hE : E.PosSemidef) :
    0 ≤ (Matrix.trace ((∑ a, F a*ρ*(F a)ᴴ) *
        (∑ b, F b*E*(F b)ᴴ))).re := by
  obtain ⟨B, rfl⟩ := psd_factor ρ hρ
  obtain ⟨A, rfl⟩ := psd_factor E hE
  rw [pair_gram F A B]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

#print axioms psd_factor
#print axioms kraus_support_actual
#print axioms kraus_trace_nonnegative

end KrausGramProof
end ForgettingQuantum
