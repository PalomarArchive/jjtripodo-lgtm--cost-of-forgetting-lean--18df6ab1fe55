module

public import ForgettingQuantumReferenceLossProof
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Ring

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace UniformChoiBlockProof
open PlatypusBlockEntropy PlatypusTraceExpVariational PlatypusInertiaResolvent
open ReferencePinchEntropyProof ReferenceLossProof KrausFrenkelProof

theorem entropy_congr {N : Type*} [Fintype N] [DecidableEq N]
    {A B : Matrix N N ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A=B) :
    matEntropy hA = matEntropy hB := by
  subst B
  rfl

theorem uniform_block_entropy {N K : Type*} [Fintype N] [DecidableEq N]
    [Fintype K] [DecidableEq K]
    (A : Matrix (N×K) (N×K) ℂ) (hA : A.IsHermitian)
    (R : K → Matrix N N ℂ) (hR : ∀ k, (R k).IsHermitian)
    (c : ℝ) (hc : 0 < c)
    (hb : ∀ k, blockAt A k = (c:ℂ) • R k)
    (ht : ∀ k, (R k).trace.re = 1) :
    matEntropy (refPinch_hermitian hA) =
      c*(∑ k, matEntropy (hR k)) - (Fintype.card K : ℝ)*(c*Real.log c) := by
  have he (k : K) : matEntropy (blockAt_hermitian hA k) =
      c*matEntropy (hR k) - c*Real.log c := by
    calc
      _ = matEntropy (smul_hermitian (hR k) c) :=
        entropy_congr _ _ (hb k)
      _ = _ := by rw [entropy_scale (hR k) hc, ht k, mul_one]
  change matEntropy (block_hermitian (blockAt A) (blockAt_hermitian hA)) = _
  rw [block_entropy (blockAt A) (blockAt_hermitian hA)]
  simp_rw [he,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp
  ring

theorem uniform_block_entropy_loss {N K J : Type*}
    [Fintype N] [DecidableEq N] [Fintype K] [DecidableEq K] [Fintype J]
    (F : J → Matrix N N ℂ) (hTP : (∑ a, (F a)ᴴ*F a) = 1)
    (A : Matrix (N×K) (N×K) ℂ) (hA : A.PosSemidef)
    (R : K → Matrix N N ℂ) (hR : ∀ k, (R k).PosSemidef)
    (c : ℝ) (hc : 0 < c)
    (hb : ∀ k, blockAt A k = (c:ℂ) • R k)
    (ht : ∀ k, (R k).trace.re = 1) :
    c*(∑ k, (matEntropy (forward_psd F (hR k)).isHermitian -
      matEntropy (hR k).isHermitian)) ≤
      matEntropy (forward_psd (lift F) hA).isHermitian - matEntropy hA.isHermitian := by
  have hnext (k : K) :
      blockAt (forward (lift F) A) k = (c:ℂ) • forward F (R k) := by
    rw [blockAt_forward_lift,hb]
    unfold forward
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  have ht' (k : K) : (forward F (R k)).trace.re = 1 :=
    (forward_trace F hTP (R k)).trans (ht k)
  have hD := reference_dephasing_loss F hTP A hA
  rw [uniform_block_entropy (forward (lift F) A) (forward_psd (lift F) hA).isHermitian
      (fun k => forward F (R k)) (fun k => (forward_psd F (hR k)).isHermitian)
      c hc hnext ht',
    uniform_block_entropy A hA.isHermitian R (fun k => (hR k).isHermitian) c hc hb ht] at hD
  rw [Finset.sum_sub_distrib,mul_sub]
  linarith only [hD]

#print axioms entropy_congr
#print axioms uniform_block_entropy
#print axioms uniform_block_entropy_loss

end UniformChoiBlockProof
end ForgettingQuantum
