module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! Source-only finite moment-polytope reduction. This proves that a
concave objective can be minimized on at most two input letters, without
invoking an extreme-point theorem or assuming a zero-probability letter
has a conditional distribution. -/
@[expose] public section

namespace ForgettingClassicalTwoSupport
open Finset Set
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def positiveSupport (p : I → ℝ) : Finset I := Finset.univ.filter (fun i => 0<p i)

def fibre (h : I → ℝ) (t : ℝ) : Set (I → ℝ) :=
  {p | (∀ i,0≤p i) ∧ (∑ i,p i)=1 ∧ (∑ i,p i*h i)=t}

omit [DecidableEq I] in
/-- A nonzero direction of zero total mass and zero h-moment, supported
on the three chosen letters. If h is constant on the three points,
the direction simply transfers mass between the first two. -/
theorem three_supported_direction (h : I → ℝ) (a b c : I)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    ∃ d : I → ℝ, d≠0 ∧
      (∀ i, i≠a → i≠b → i≠c → d i=0) ∧
      (∑ i,d i)=0 ∧ (∑ i,d i*h i)=0 := by
  classical
  let at3 := fun A B C : ℝ => fun i : I =>
    (if i=a then A else 0)+(if i=b then B else 0)+(if i=c then C else 0)
  have za (A B C : ℝ) : at3 A B C a=A := by simp [at3,hab,hac]
  have zb (A B C : ℝ) : at3 A B C b=B := by simp [at3,hab.symm,hbc]
  have zc (A B C : ℝ) : at3 A B C c=C := by simp [at3,hac.symm,hbc.symm]
  have hout (A B C : ℝ) (i : I) (ha : i≠a) (hb : i≠b) (hc : i≠c) :
      at3 A B C i=0 := by simp [at3,ha,hb,hc]
  have hs (A B C : ℝ) : (∑ i,at3 A B C i)=A+B+C := by
    simp [at3,Finset.sum_add_distrib]
  have hm (A B C : ℝ) : (∑ i,at3 A B C i*h i)=A*h a+B*h b+C*h c := by
    simp [at3,add_mul,ite_mul,Finset.sum_add_distrib]
  by_cases H : h a=h b ∧ h b=h c
  · refine ⟨at3 1 (-1) 0,?_,hout _ _ _,?_,?_⟩
    · intro hz
      have E := congrFun hz a
      simp [za] at E
    · rw [hs]; norm_num
    · rw [hm,H.1]; ring
  · let A := h b-h c
    let B := h c-h a
    let C := h a-h b
    refine ⟨at3 A B C,?_,hout _ _ _,?_,?_⟩
    · intro hz
      have eA := congrFun hz a
      have eC := congrFun hz c
      simp only [za,Pi.zero_apply,A] at eA
      simp only [zc,Pi.zero_apply,C] at eC
      exact H ⟨sub_eq_zero.mp eC,sub_eq_zero.mp eA⟩
    · rw [hs]; dsimp [A,B,C]; ring
    · rw [hm]; dsimp [A,B,C]; ring

omit [DecidableEq I] in
private theorem exists_both_signs (d : I → ℝ) (hn : d≠0) (hs : ∑ i,d i=0) :
    (∃ i,0<d i) ∧ (∃ i,d i<0) := by
  have no_zero_of_nonneg (hnn : ∀ i,0≤d i) : False := by
    apply hn
    funext i
    have h := Finset.single_le_sum (f := d) (fun j _ => hnn j) (Finset.mem_univ i)
    rw [hs] at h
    exact le_antisymm h (hnn i)
  have no_zero_of_nonpos (hnp : ∀ i,d i≤0) : False := by
    apply hn
    funext i
    have h := Finset.single_le_sum (f := fun j => -d j)
      (fun j _ => neg_nonneg.mpr (hnp j)) (Finset.mem_univ i)
    rw [Finset.sum_neg_distrib,hs,neg_zero] at h
    exact le_antisymm (hnp i) (neg_nonpos.mp h)
  constructor
  · by_contra! h
    exact no_zero_of_nonpos h
  · by_contra! h
    exact no_zero_of_nonneg h

omit [DecidableEq I] in
/-- Maximum safe displacement in one direction; some positive-mass
letter is killed, and no letter outside support is resurrected. -/
private theorem one_boundary (p d : I → ℝ)
    (hp : ∀ i,0≤p i) (hout : ∀ i,p i=0 → d i=0) (hd : ∃ i,d i<0) :
    ∃ t : ℝ, 0<t ∧ (∀ i,0≤p i+t*d i) ∧
      positiveSupport (fun i => p i+t*d i) ⊂ positiveSupport p := by
  classical
  let N : Finset I := Finset.univ.filter fun i => d i<0
  have hN : N.Nonempty := by
    obtain ⟨i,hi⟩ := hd
    exact ⟨i,by simp [N,hi]⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image N (fun i => -(p i/(-d i))) hN
  have hjn : d j<0 := (Finset.mem_filter.mp hj).2
  have hjp : 0<p j := by
    have hne : p j≠0 := fun e => (ne_of_lt hjn) (hout j e)
    exact lt_of_le_of_ne (hp j) hne.symm
  let t := p j/(-d j)
  have ht : 0<t := div_pos hjp (neg_pos.mpr hjn)
  have hnon (i : I) : 0≤p i+t*d i := by
    by_cases hi : d i<0
    · have hmax' := hmax i (by simp [N,hi])
      have hmin : t≤p i/(-d i) := by
        change -(p i/(-d i)) ≤ -t at hmax'
        linarith
      have hmul := (le_div_iff₀ (neg_pos.mpr hi)).mp hmin
      linarith
    · exact add_nonneg (hp i) (mul_nonneg ht.le (le_of_not_gt hi))
  have hzero : p j+t*d j=0 := by
    dsimp [t]
    field_simp [ne_of_lt hjn]; ring
  have hsub : positiveSupport (fun i => p i+t*d i) ⊆ positiveSupport p := by
    intro i hi
    have hs : 0<p i+t*d i := (Finset.mem_filter.mp hi).2
    have hne : p i≠0 := by
      intro h0
      rw [h0,hout i h0,mul_zero,add_zero] at hs
      exact (lt_irrefl _ hs)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_ne (hp i) hne.symm⟩
  refine ⟨t,ht,hnon,Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩⟩
  intro E
  have hmem : j∈positiveSupport p := by simp [positiveSupport,hjp]
  rw [← E] at hmem
  simp [positiveSupport,hzero] at hmem

omit [DecidableEq I] in
/-- A moment-preserving chord through any feasible mass vector with ≥3
positive entries, terminating at two strictly smaller supports. -/
theorem three_support_chord (h : I → ℝ) (t : ℝ) (p : I → ℝ)
    (hp : p ∈ fibre h t) (hbig : 2<(positiveSupport p).card) :
    ∃ pplus pminus : I → ℝ, ∃ α β : ℝ,
      pplus∈fibre h t ∧ pminus∈fibre h t ∧
      (positiveSupport pplus).card<(positiveSupport p).card ∧
      (positiveSupport pminus).card<(positiveSupport p).card ∧
      0<α ∧ 0<β ∧ α+β=1 ∧ α • pplus+β • pminus=p := by
  classical
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := Finset.two_lt_card.mp hbig
  obtain ⟨d,hd,hout,hs,hm⟩ := three_supported_direction h a b c hab hac hbc
  have hzero (i : I) (hi : p i=0) : d i=0 := by
    apply hout i <;> intro e <;> subst i <;> simp [positiveSupport,hi] at *
  obtain ⟨hpos,hneg⟩ := exists_both_signs d hd hs
  obtain ⟨r,hr,hrp,hrsub⟩ := one_boundary p d hp.1 hzero hneg
  obtain ⟨s,hsp,hsm,hssub⟩ := one_boundary p (-d) hp.1
    (fun j hj => by simp [hzero j hj]) (by
      obtain ⟨j,hj⟩ := hpos
      exact ⟨j,neg_neg_of_pos hj⟩)
  let pplus := fun i => p i+r*d i
  let pminus := fun i => p i+s*(-d) i
  have hplus : pplus∈fibre h t := by
    refine ⟨hrp,?_,?_⟩
    · simp [pplus,Finset.sum_add_distrib,← Finset.mul_sum,hp.2.1,hs]
    · simp [pplus,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,hp.2.2,hm]
  have hminus : pminus∈fibre h t := by
    refine ⟨hsm,?_,?_⟩
    · simp [pminus,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_neg_distrib,hp.2.1,hs]
    · simp [pminus,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,neg_mul,
        Finset.sum_neg_distrib,hp.2.2,hm]
  have hden : 0<r+s := add_pos hr hsp
  refine ⟨pplus,pminus,s/(r+s),r/(r+s),hplus,hminus,
    Finset.card_lt_card hrsub,Finset.card_lt_card hssub,
    div_pos hsp hden,div_pos hr hden,?_,?_⟩
  · field_simp [hden.ne']; ring
  · funext i
    change s/(r+s)*(p i+r*d i)+r/(r+s)*(p i+s*(-d i))=p i
    field_simp [hden.ne']; ring

omit [DecidableEq I] in
/-- Actual support reduction, rather than a vertex theorem premise.
Every feasible p is dominated by some feasible mass on at most two
letters for any concave objective restricted to that moment slice. -/
theorem exists_two_support_le (h : I → ℝ) (t : ℝ) (F : (I → ℝ) → ℝ)
    (hF : ConcaveOn ℝ (fibre h t) F) (p : I → ℝ) (hp : p∈fibre h t) :
    ∃ q ∈ fibre h t, (positiveSupport q).card≤2 ∧ F q≤F p := by
  have H (n : ℕ) : ∀ p : I → ℝ, (positiveSupport p).card=n → p∈fibre h t →
      ∃ q ∈ fibre h t, (positiveSupport q).card≤2 ∧ F q≤F p := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p hn hp
      by_cases ht : (positiveSupport p).card≤2
      · exact ⟨p,hp,ht,le_rfl⟩
      · obtain ⟨pplus,pminus,α,β,hplus',hminus',hsmallplus,hsmallminus,ha,hb,hs,hlin⟩ :=
          three_support_chord h t p hp (lt_of_not_ge ht)
        have hcon := hF.2 hplus' hminus' ha.le hb.le hs
        rw [hlin] at hcon
        have Hsmall : F pplus≤F p ∨ F pminus≤F p := by
          by_contra! Hbad
          have H₁ := mul_lt_mul_of_pos_left Hbad.1 ha
          have H₂ := mul_lt_mul_of_pos_left Hbad.2 hb
          simp only [smul_eq_mul] at hcon
          nlinarith [congrArg (fun r : ℝ => r*F p) hs]
        rcases Hsmall with Hsmall | Hsmall
        · obtain ⟨q,hq,h2,hqF⟩ := ih _ (hn ▸ hsmallplus) pplus rfl hplus'
          exact ⟨q,hq,h2,hqF.trans Hsmall⟩
        · obtain ⟨q,hq,h2,hqF⟩ := ih _ (hn ▸ hsmallminus) pminus rfl hminus'
          exact ⟨q,hq,h2,hqF.trans Hsmall⟩
  exact H _ p rfl hp

#print axioms ForgettingClassicalTwoSupport.three_supported_direction
#print axioms ForgettingClassicalTwoSupport.three_support_chord
#print axioms ForgettingClassicalTwoSupport.exists_two_support_le
end
end ForgettingClassicalTwoSupport
