module

public import ForgettingClassicalRelabelTwoRows

/-! Null-safe affine transport of the actual table variance. In particular,
the Bool score h=b+a sign has variance exactly a² times sign variance. -/
@[expose] public section

namespace ForgettingClassicalAffineVariance
open Set
open ForgettingClassicalTwoSupport (fibre)
open ForgettingClassicalFixedChannel
noncomputable section

variable {I U : Type*} [Fintype I] [DecidableEq I] [Fintype U]

omit [DecidableEq I] [Fintype U] in
theorem affine_moment (K : I → U → ℝ) (p X : I → ℝ) (b a : ℝ) (u : U) :
    outMoment K (fun i => b+a*X i) p u =
      b*outMass K p u+a*outMoment K X p u := by
  unfold outMoment outMass
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem perspective_affine (d n b a : ℝ) (hz : d=0 → n=0) :
    perspective d (b*d+a*n) =
      b^2*d+2*b*a*n+a^2*perspective d n := by
  by_cases hd : d=0
  · simp [perspective,hd,hz hd]
  · unfold perspective
    field_simp [hd]; ring

omit [DecidableEq I] in
theorem affine_fixedVariance (K : I → U → ℝ) (p X : I → ℝ) (μ b a : ℝ)
    (hK : ∀ i u,0≤K i u) (hn : ∀ i,∑ u,K i u=1)
    (hX : ∀ i,X i∈Icc (-1:ℝ) 1) (hp : p∈fibre X μ) :
    fixedVariance K (fun i => b+a*X i) (b+a*μ) p =
      a^2*fixedVariance K X μ p := by
  have hz u (H : outMass K p u=0) : outMoment K X p u=0 := by
    obtain ⟨_,hl,hu⟩ := out_bounds K X μ hK hX hp u
    rw [H] at hl hu
    linarith
  have ht := total_output K X μ hn hp
  unfold fixedVariance
  simp only [affine_moment]
  simp_rw [perspective_affine _ _ b a (hz _)]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,ht.1,ht.2]
  ring

theorem sign_variance_coordinate
    (d n : U → ℝ) (μ : ℝ)
    (hd : ∀ u,0≤d u) (hn : ∀ u,-d u≤n u ∧ n u≤d u)
    (hd1 : ∑ u,d u=1)
    (hV : 0≤(∑ u,perspective (d u) (n u))-μ^2) :
    ∃ z∈Icc (0:ℝ) 1,
      (∑ u,d u*(posterior (d u) (n u))^2)=μ^2+(1-μ^2)*z := by
  have hq (u : U) : d u*(posterior (d u) (n u))^2=perspective (d u) (n u) := by
    by_cases hz : d u=0
    · simp [posterior,perspective,hz]
    · unfold posterior perspective
      field_simp [hz]
  simp only [hq]
  let V := (∑ u,perspective (d u) (n u))-μ^2
  let l := 1-μ^2
  have hVl : V≤l := by
    have H : ∑ u,perspective (d u) (n u)≤1 := by
      rw [← hd1]
      exact Finset.sum_le_sum (fun u _ => perspective_le_mass (hd u) (hn u))
    dsimp [V,l]
    linarith
  have hl : 0≤l := hV.trans hVl
  by_cases hz : l=0
  · have hV0 : V=0 := le_antisymm (hVl.trans hz.le) hV
    refine ⟨0,by norm_num,?_⟩
    dsimp [V] at hV0
    linarith
  · have hp : 0<l := lt_of_le_of_ne hl (fun e => hz e.symm)
    refine ⟨V/l,⟨div_nonneg hV hl,(div_le_iff₀ hp).mpr (by simpa using hVl)⟩,?_⟩
    change _ = μ^2+l*(V/l)
    field_simp [hz]
    dsimp [V]
    ring

#print axioms ForgettingClassicalAffineVariance.affine_fixedVariance
#print axioms ForgettingClassicalAffineVariance.sign_variance_coordinate
end
end ForgettingClassicalAffineVariance
