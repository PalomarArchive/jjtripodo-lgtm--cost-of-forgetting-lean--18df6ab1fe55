module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
meta import Mathlib.Tactic.ByContra

@[expose] public section

open scoped Matrix BigOperators

namespace ForgettingQuantum
namespace KrausGramProof

private theorem summand_zero_of_nonneg_total {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (ht : (∑ i, f i) = 0) (i : ι) :
    f i = 0 := by
  apply le_antisymm _ (hf i)
  by_contra! hi
  have hs : 0 < ∑ j, f j :=
    Finset.sum_pos' (fun j _ => hf j) ⟨i, Finset.mem_univ i, hi⟩
  rw [ht] at hs
  exact (lt_irrefl (0:ℝ)) hs

theorem amplitude_support {X Y K : Type*} [Fintype X] [Fintype Y] [Fintype K]
    (c : X → Y → K → K → ℂ) (z : X → Y → ℂ)
    (htp : ∀ x y, (∑ a, c x y a a) = z x y)
    (hq : (∑ x, ∑ y, ∑ a, ∑ b, ‖c x y a b‖^2) = 0) :
    (∑ x, ∑ y, ‖z x y‖^2) = 0 := by
  have hn (x : X) (y : Y) (a b : K) : 0 ≤ ‖c x y a b‖^2 := sq_nonneg _
  have hx (x : X) : (∑ y, ∑ a, ∑ b, ‖c x y a b‖^2) = 0 :=
    summand_zero_of_nonneg_total _
      (fun i => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => hn i j a b) hq x
  have hy (x : X) (y : Y) : (∑ a, ∑ b, ‖c x y a b‖^2) = 0 :=
    summand_zero_of_nonneg_total _
      (fun j => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hn x j a b) (hx x) y
  have ha (x : X) (y : Y) (a : K) : (∑ b, ‖c x y a b‖^2) = 0 :=
    summand_zero_of_nonneg_total _
      (fun k => Finset.sum_nonneg fun b _ => hn x y k b) (hy x y) a
  have hc (x : X) (y : Y) (a : K) : c x y a a = 0 := by
    have h0 : ‖c x y a a‖^2 = 0 :=
      summand_zero_of_nonneg_total _ (hn x y a) (ha x y a) a
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hz (x : X) (y : Y) : z x y = 0 := by rw [← htp x y]; simp [hc]
  simp [hz]

theorem trace_gram_real {X Y : Type*} [Fintype X] [Fintype Y]
    (D : Matrix X Y ℂ) :
    (Matrix.trace (D*Dᴴ)).re = ∑ x, ∑ y, ‖D x y‖^2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [← Complex.normSq_eq_norm_sq]
  change (D x y * (starRingEnd ℂ) (D x y)).re = Complex.normSq (D x y)
  rw [Complex.mul_conj, Complex.ofReal_re]

theorem trace_factor_gram {N X Y : Type*} [Fintype N] [Fintype X] [Fintype Y]
    (A : Matrix N X ℂ) (B : Matrix N Y ℂ) :
    (Matrix.trace ((B*Bᴴ)*(A*Aᴴ))).re = ∑ x, ∑ y, ‖(Aᴴ*B) x y‖^2 := by
  have h : Matrix.trace ((B*Bᴴ)*(A*Aᴴ)) =
      Matrix.trace ((Aᴴ*B)*(Aᴴ*B)ᴴ) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = Matrix.trace ((B*Bᴴ*A)*Aᴴ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Aᴴ*(B*Bᴴ*A)) := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [h]
  exact trace_gram_real (Aᴴ*B)

theorem amplitude_tp {N X Y K : Type*} [Fintype N] [Fintype X] [Fintype Y]
    [Fintype K] [DecidableEq N] (F : K → Matrix N N ℂ)
    (A : Matrix N X ℂ) (B : Matrix N Y ℂ)
    (h : (∑ a, (F a)ᴴ*F a) = 1) :
    (∑ a, (F a*A)ᴴ*(F a*B)) = Aᴴ*B := by
  calc
    _ = ∑ a, (Aᴴ*((F a)ᴴ*F a))*B := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (Aᴴ*(∑ a, (F a)ᴴ*F a))*B := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = _ := by rw [h, Matrix.mul_one]

theorem pair_gram {N X Y K : Type*} [Fintype N] [Fintype X] [Fintype Y]
    [Fintype K] (F : K → Matrix N N ℂ) (A : Matrix N X ℂ) (B : Matrix N Y ℂ) :
    (Matrix.trace ((∑ a, F a*(B*Bᴴ)*(F a)ᴴ) *
        (∑ b, F b*(A*Aᴴ)*(F b)ᴴ))).re =
      ∑ a, ∑ b, ∑ x, ∑ y, ‖((F b*A)ᴴ*(F a*B)) x y‖^2 := by
  rw [Matrix.sum_mul]
  simp_rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using
    trace_factor_gram (F b*A) (F a*B)

theorem factored_support {N X Y K : Type*} [Fintype N] [DecidableEq N]
    [Fintype X] [Fintype Y] [Fintype K]
    (F : K → Matrix N N ℂ) (A : Matrix N X ℂ) (B : Matrix N Y ℂ)
    (htp : (∑ a, (F a)ᴴ*F a) = 1)
    (hq : (Matrix.trace ((∑ a, F a*(B*Bᴴ)*(F a)ᴴ) *
        (∑ b, F b*(A*Aᴴ)*(F b)ᴴ))).re = 0) :
    (Matrix.trace ((B*Bᴴ)*(A*Aᴴ))).re = 0 := by
  let c : X → Y → K → K → ℂ := fun x y a b => ((F b*A)ᴴ*(F a*B)) x y
  let z : X → Y → ℂ := fun x y => (Aᴴ*B) x y
  have hd (x : X) (y : Y) : (∑ a, c x y a a) = z x y := by
    have hh := congrArg (fun M : Matrix X Y ℂ => M x y) (amplitude_tp F A B htp)
    simpa only [Matrix.sum_apply, c, z] using hh
  have h1 : (∑ a, ∑ b, ∑ x, ∑ y, ‖c x y a b‖^2) = 0 := by
    rw [pair_gram F A B] at hq
    exact hq
  have ht : (∑ x, ∑ y, ∑ a, ∑ b, ‖c x y a b‖^2) = 0 := by
    calc
      _ = ∑ x, ∑ a, ∑ y, ∑ b, ‖c x y a b‖^2 :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ a, ∑ x, ∑ y, ∑ b, ‖c x y a b‖^2 := Finset.sum_comm
      _ = ∑ a, ∑ x, ∑ b, ∑ y, ‖c x y a b‖^2 :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
      _ = ∑ a, ∑ b, ∑ x, ∑ y, ‖c x y a b‖^2 :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = 0 := h1
  rw [trace_factor_gram A B]
  exact amplitude_support c z hd ht

#print axioms amplitude_support
#print axioms trace_gram_real
#print axioms trace_factor_gram
#print axioms amplitude_tp
#print axioms pair_gram
#print axioms factored_support

end KrausGramProof
end ForgettingQuantum
