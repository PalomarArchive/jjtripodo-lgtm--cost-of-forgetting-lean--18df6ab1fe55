module

public import ForgettingQuantumOppositeTangentProof
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.ByContra

@[expose] public section

open Set

namespace ForgettingQuantum
namespace OppositePairProof
open OppositeCurvatureProof OppositeEndpointProof OppositeSqrtConvexProof OppositeTangentProof

theorem rootPairLower (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hh : ∀ p ∈ Ioo (0:ℝ) 1, 4*p*(1-p)*C^2 ≤ p*A^2+(1-p)*B^2) :
    2*C ≤ A+B := by
  by_contra! hn
  let δ := (2*C-A-B)/4
  let U := A+δ
  let V := B+δ
  have hd : 0 < δ := by unfold δ; linarith only [hn]
  have hU : 0 < U := add_pos_of_nonneg_of_pos hA hd
  have hV : 0 < V := add_pos_of_nonneg_of_pos hB hd
  let p := V/(U+V)
  have hUV : 0 < U+V := add_pos hU hV
  have hp0 : 0 < p := div_pos hV hUV
  have hp1 : p < 1 := (div_lt_one hUV).2 (by linarith only [hU])
  have hA' : A ≤ U := by change A ≤ A+δ; linarith only [hd]
  have hB' : B ≤ V := by change B ≤ B+δ; linarith only [hd]
  have ha : A^2 ≤ U^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hA') (add_nonneg hA hU.le)]
  have hb : B^2 ≤ V^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hB') (add_nonneg hB hV.le)]
  have h := (hh p ⟨hp0,hp1⟩).trans (add_le_add
    (mul_le_mul_of_nonneg_left ha hp0.le)
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hp1.le)))
  have he : 1-p = U/(U+V) := by
    unfold p
    field_simp [hUV.ne'] ; ring
  have hR : p*U^2+(1-p)*V^2 = U*V := by
    rw [he]
    unfold p
    field_simp [hUV.ne']
  have hL : 4*p*(1-p)*C^2 = 4*(U*V)*C^2/(U+V)^2 := by
    rw [he]
    unfold p
    field_simp [hUV.ne']
  rw [hL,hR] at h
  have h1 := (div_le_iff₀ (sq_pos_of_pos hUV)).mp h
  have h2 : 4*C^2 ≤ (U+V)^2 := by
    apply (mul_le_mul_iff_right₀ (mul_pos hU hV)).mp
    nlinarith only [h1]
  have h3 : U+V < 2*C := by
    change A + (2*C-A-B)/4 + (B + (2*C-A-B)/4) < 2*C
    linarith only [hn]
  have hp : 0 < (2*C-(U+V))*(2*C+(U+V)) := by
    apply mul_pos (sub_pos.mpr h3)
    nlinarith only [hC,hUV]
  nlinarith only [h2,hp]

theorem rootPairFromJensen {d₁ d₂ D J : ℝ}
    (hd₁ : 0 ≤ d₁+D) (hd₂ : 0 ≤ d₂+D) (hD : 0 ≤ D) (hJ : 0 ≤ J+D)
    (gap : ∀ p ∈ Ioo (0:ℝ) 1,
      4*p*(1-p)*J + D ≤ p*d₁+(1-p)*d₂+D) :
    2*Real.sqrt (J+D) ≤ Real.sqrt (d₁+D)+Real.sqrt (d₂+D) := by
  apply rootPairLower _ _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  intro p hp
  rw [Real.sq_sqrt hJ, Real.sq_sqrt hd₁, Real.sq_sqrt hd₂]
  have hfour : 4*p*(1-p) ≤ 1 := by nlinarith only [sq_nonneg (2*p-1)]
  have hm := mul_le_mul_of_nonneg_right hfour hD
  have hh := gap p hp
  nlinarith only [hh,hm]

theorem exists_right_linear_charge {S : Set ℝ} {lower upper : ℝ → ℝ}
    (hne : S.Nonempty) (hop : ∀ x ∈ S, ∀ y ∈ S, lower x ≤ upper y) :
    ∃ γ : ℝ, ∀ x ∈ S, lower x ≤ γ ∧ γ ≤ upper x := by
  obtain ⟨x₀,hx₀⟩ := hne
  let T := lower '' S
  have hb : BddAbove T := ⟨upper x₀, by
    rintro _ ⟨x,hx,rfl⟩
    exact hop x hx x₀ hx₀⟩
  have ht : T.Nonempty := ⟨lower x₀, ⟨x₀,hx₀,rfl⟩⟩
  refine ⟨sSup T, fun x hx => ⟨le_csSup hb ⟨x,hx,rfl⟩, ?_⟩⟩
  exact csSup_le ht (by rintro _ ⟨y,hy,rfl⟩; exact hop y hy x hx)

#print axioms rootPairLower
#print axioms rootPairFromJensen
#print axioms exists_right_linear_charge

end OppositePairProof
end ForgettingQuantum

