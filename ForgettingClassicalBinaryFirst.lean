module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Source-only finite analytic hinge of the first binary channel.  The
upstream identities identifying conditional biases with PFR MI are separate. -/
@[expose] public section

namespace ForgettingClassicalBinaryFirst
open Set
noncomputable section

theorem chord_scale (G : ℝ → ℝ)
    (hG : ConvexOn ℝ (Icc (0 : ℝ) 1) G) (hzero : G 0 = 0)
    {u z : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    G u + (1-u)*G z ≤ G (u+(1-u)*z) := by
  let c := u+(1-u)*z
  have hl : 0≤1-u := sub_nonneg.mpr hu.2
  have h0 : 0≤c := add_nonneg hu.1 (mul_nonneg hl hz.1)
  have h1 : c≤1 := by
    dsimp [c]
    nlinarith [mul_nonneg hl (sub_nonneg.mpr hz.2)]
  have huc : u≤c := le_add_of_nonneg_right (mul_nonneg hl hz.1)
  have hzc : z≤c := by
    dsimp [c]
    nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hz.2)]
  rcases h0.eq_or_lt with he | hp
  · have hu0 : u=0 := le_antisymm (huc.trans he.symm.le) hu.1
    have hz0 : z=0 := le_antisymm (hzc.trans he.symm.le) hz.1
    simp [hu0,hz0,hzero]
  have chord (x : ℝ) (hx : 0≤x) (hxc : x≤c) : G x≤(x/c)*G c := by
    have hq : 0≤x/c := div_nonneg hx hp.le
    have hq' : x/c≤1 := (div_le_iff₀ hp).mpr (by simpa using hxc)
    have H := hG.2 (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
      (show c ∈ Icc 0 1 from ⟨hp.le,h1⟩) (sub_nonneg.mpr hq') hq
      (show 1-x/c+x/c=1 by ring)
    simpa [smul_eq_mul,hzero,div_mul_cancel₀ x hp.ne'] using H
  calc
    G u+(1-u)*G z ≤ (u/c)*G c+(1-u)*((z/c)*G c) :=
      add_le_add (chord u hu.1 huc) (mul_le_mul_of_nonneg_left (chord z hz.1 hzc) hl)
    _ = G c := by
      rw [show (u/c)*G c+(1-u)*((z/c)*G c) = (c/c)*G c by dsimp [c]; ring]
      simp [hp.ne']

theorem first_cost_from_squared_bias {U : Type} [Fintype U]
    (G : ℝ → ℝ) (hG : ConvexOn ℝ (Icc (0 : ℝ) 1) G) (hzero : G 0=0)
    (p s : U → ℝ) (hp : ∀ i,0≤p i) (hprob : ∑ i,p i=1)
    (hs : ∀ i,s i∈Icc (0 : ℝ) 1)
    {u z : ℝ} (hu : u∈Icc (0 : ℝ) 1) (hz : z∈Icc (0 : ℝ) 1)
    (hsum : ∑ i,p i*s i=u+(1-u)*z) :
    (1-u)*G z ≤ (∑ i,p i*G (s i))-G u := by
  classical
  have hj : G (∑ i,p i*s i) ≤ ∑ i,p i*G (s i) := by
    simpa only [smul_eq_mul] using hG.map_sum_le
      (fun i _ => hp i) hprob (fun i _ => hs i)
  rw [hsum] at hj
  linarith [chord_scale G hG hzero hu hz]

#print axioms ForgettingClassicalBinaryFirst.chord_scale
#print axioms ForgettingClassicalBinaryFirst.first_cost_from_squared_bias
end
end ForgettingClassicalBinaryFirst
