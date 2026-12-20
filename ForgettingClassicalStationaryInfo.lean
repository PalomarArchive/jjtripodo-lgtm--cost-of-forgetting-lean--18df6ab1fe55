module

public import ForgettingClassicalActualScreens
public import ForgettingClassicalTwoCuts

@[expose] public section

namespace ForgettingClassicalStationaryInfo
open Matrix MeasureTheory ProbabilityTheory Filter Set
open ForgettingClassicalFinitePath ForgettingClassicalAtomMeasure
  ForgettingClassicalLiteralRectangle ForgettingClassicalActualScreens
open scoped ENNReal BigOperators ProbabilityTheory
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S]

variable {Ω V : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

omit [MeasurableSingletonClass Ω] in
theorem atom_map_grouped (w : Ω → ℝ≥0∞) (f : Ω → V) (hf : Measurable f) :
    Measure.map f (atomMeasure w) = atomMeasure (grouped w f) := by
  ext U hU
  rw [Measure.map_apply hf hU,atom_preimage_grouped w f hf U hU,
    atomMeasure_apply _ _ hU]

omit [MeasurableSingletonClass Ω] in
theorem atom_singleton_grouped (w : Ω → ℝ≥0∞) (f : Ω → V) (hf : Measurable f) (v : V) :
    atomMeasure w (f ⁻¹' {v}) = grouped w f v := by
  rw [atom_preimage_grouped w f hf _ (.singleton v)]
  calc
    _ = ∑ x ∈ ({v} : Finset V), grouped w f x := by
      apply Finset.sum_congr
      · ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff,
          Finset.mem_singleton]
      · intro x _
        rfl
    _ = _ := Finset.sum_singleton _ _

theorem joint_info_of_grouped {X Y : Ω → S} (w : Ω → ℝ≥0∞)
    (q : S × S → ℝ≥0∞) (h : ∀ a b, grouped w (fun x => (X x,Y x)) (a,b)=q (a,b)) :
    mutualInfo X Y (atomMeasure w) = mutualInfo Prod.fst Prod.snd (atomMeasure q) := by
  have hi : IdentDistrib (fun x => (X x,Y x)) (fun v : S × S => (v.1,v.2))
      (atomMeasure w) (atomMeasure q) := by
    refine ⟨Measurable.of_discrete.aemeasurable,measurable_id.aemeasurable,?_⟩
    rw [atom_map_grouped w _ .of_discrete,
      show (fun v : S × S => (v.1,v.2))=id from funext (fun v => by cases v; rfl),
      Measure.map_id]
    congr 1
    funext v
    exact h v.1 v.2
  exact hi.mutualInfo_eq

private theorem real_fibre_of_equiv_of_fst {D T J : Type*} [Fintype D] [Fintype T]
    [Fintype J] [DecidableEq T] (w : D → ℝ) (e : D ≃ T × J) (f : D → T)
    (hf : ∀ x, f x = (e x).1) (t : T) :
    (∑ x ∈ Finset.univ.filter (fun x => f x = t), w x) =
      ∑ j, w (e.symm (t,j)) := by
  calc
    _ = ∑ x ∈ Finset.univ.filter (fun x => (e x).1 = t), w x := by
      apply Finset.sum_congr
      · ext x
        simp only [Finset.mem_filter, hf x]
      · intro x _
        rfl
    _ = _ := real_fibre_of_equiv w e t

section ExactPairFibres
variable (π : S → ℝ) (P Q R : ForgettingClassicalFinitePath.K (S := S))
  (hπ₀ : ∀ s,0≤π s) (hP₀ : ∀ s t,0≤P s t)
  (hQ₀ : ∀ s t,0≤Q s t) (hR₀ : ∀ s t,0≤R s t)
include hπ₀ hP₀ hQ₀ hR₀


private def permAM : PathSpace S ≃ (S × S) × (S × S × S) where
  toFun p := ((A p,M p),(C p,B p,Z p))
  invFun p := (p.2.1,p.1.1,p.1.2,p.2.2.1,p.2.2.2)
  left_inv := by intro p; rfl
  right_inv := by intro p; rfl

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem pairAM (hP : rowOne P) (hR : rowOne R) (hsP : invariant π P) (a x : S) :
    grouped (pathWeight π P Q R) (fun p => (A p,M p)) (a,x) = ENNReal.ofReal (π a*Q a x) := by
  unfold pathWeight
  rw [show (fun s : PathSpace S => ENNReal.ofReal (path π P Q R (C s) (A s) (M s) (B s) (Z s))) =
        ENNReal.ofReal ∘ pathValue π P Q R from rfl,
    grouped_ofReal (pathValue π P Q R)
      (show ∀ s : PathSpace S, 0 ≤ pathValue π P Q R s from
        fun _ => path_nonneg hπ₀ hP₀ hQ₀ hR₀ _ _ _ _ _),
    real_fibre_of_equiv_of_fst (pathValue π P Q R) permAM (fun p => (A p,M p)) (fun _ => rfl)]
  congr 1
  simp only [Fintype.sum_prod_type]
  change (∑ c : S, ∑ b : S, ∑ z : S, path π P Q R c a x b z) = π a * Q a x
  simp_rw [screen_M_C_given_A π P Q R hP hR]
  change (∀ y : S, ∑ x, π x * P x y = π y) at hsP
  simp only [← Finset.sum_mul,hsP]

private def permCM : PathSpace S ≃ (S × S) × (S × S × S) where
  toFun p := ((C p,M p),(A p,B p,Z p))
  invFun p := (p.1.1,p.2.1,p.1.2,p.2.2.1,p.2.2.2)
  left_inv := by intro p; rfl
  right_inv := by intro p; rfl

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem pairCM (hP : rowOne P) (hR : rowOne R)  (c x : S) :
    grouped (pathWeight π P Q R) (fun p => (C p,M p)) (c,x) = ENNReal.ofReal (π c*(P*Q) c x) := by
  unfold pathWeight
  rw [show (fun s : PathSpace S => ENNReal.ofReal (path π P Q R (C s) (A s) (M s) (B s) (Z s))) =
        ENNReal.ofReal ∘ pathValue π P Q R from rfl,
    grouped_ofReal (pathValue π P Q R)
      (show ∀ s : PathSpace S, 0 ≤ pathValue π P Q R s from
        fun _ => path_nonneg hπ₀ hP₀ hQ₀ hR₀ _ _ _ _ _),
    real_fibre_of_equiv_of_fst (pathValue π P Q R) permCM (fun p => (C p,M p)) (fun _ => rfl)]
  congr 1
  simp only [Fintype.sum_prod_type]
  change (∑ a : S, ∑ b : S, ∑ z : S, path π P Q R c a x b z) = π c * (P * Q) c x
  simp_rw [screen_M_C_given_A π P Q R hP hR]
  rw [Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

private def permMB : PathSpace S ≃ (S × S) × (S × S × S) where
  toFun p := ((M p,B p),(Z p,A p,C p))
  invFun p := (p.2.2.2,p.2.2.1,p.1.1,p.1.2,p.2.1)
  left_inv := by intro p; rfl
  right_inv := by intro p; rfl

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem pairMB (hsP : invariant π P) (hsQ : invariant π Q) (hP : rowOne P) (x b : S) :
    grouped (pathWeight π P Q R) (fun p => (M p,B p)) (x,b) = ENNReal.ofReal (π x*R x b) := by
  unfold pathWeight
  rw [show (fun s : PathSpace S => ENNReal.ofReal (path π P Q R (C s) (A s) (M s) (B s) (Z s))) =
        ENNReal.ofReal ∘ pathValue π P Q R from rfl,
    grouped_ofReal (pathValue π P Q R)
      (show ∀ s : PathSpace S, 0 ≤ pathValue π P Q R s from
        fun _ => path_nonneg hπ₀ hP₀ hQ₀ hR₀ _ _ _ _ _),
    real_fibre_of_equiv_of_fst (pathValue π P Q R) permMB (fun p => (M p,B p)) (fun _ => rfl)]
  congr 1
  simp only [Fintype.sum_prod_type]
  change (∑ z : S, ∑ a : S, ∑ c : S, path π P Q R c a x b z) = π x * R x b
  simp_rw [screen_M_Z_given_B π P Q R hsP hsQ]
  change (∀ x : S, ∑ y, P x y = 1) at hP
  simp only [← Finset.mul_sum,hP,mul_one]

private def permMZ : PathSpace S ≃ (S × S) × (S × S × S) where
  toFun p := ((M p,Z p),(B p,A p,C p))
  invFun p := (p.2.2.2,p.2.2.1,p.1.1,p.2.1,p.1.2)
  left_inv := by intro p; rfl
  right_inv := by intro p; rfl

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem pairMZ (hsP : invariant π P) (hsQ : invariant π Q)  (x z : S) :
    grouped (pathWeight π P Q R) (fun p => (M p,Z p)) (x,z) = ENNReal.ofReal (π x*(R*P) x z) := by
  unfold pathWeight
  rw [show (fun s : PathSpace S => ENNReal.ofReal (path π P Q R (C s) (A s) (M s) (B s) (Z s))) =
        ENNReal.ofReal ∘ pathValue π P Q R from rfl,
    grouped_ofReal (pathValue π P Q R)
      (show ∀ s : PathSpace S, 0 ≤ pathValue π P Q R s from
        fun _ => path_nonneg hπ₀ hP₀ hQ₀ hR₀ _ _ _ _ _),
    real_fibre_of_equiv_of_fst (pathValue π P Q R) permMZ (fun p => (M p,Z p)) (fun _ => rfl)]
  congr 1
  simp only [Fintype.sum_prod_type]
  change (∑ b : S, ∑ a : S, ∑ c : S, path π P Q R c a x b z) = π x * (R * P) x z
  simp_rw [screen_M_Z_given_B π P Q R hsP hsQ]
  rw [Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

private def permCZ : PathSpace S ≃ (S × S) × (S × S × S) where
  toFun p := ((C p,Z p),(A p,M p,B p))
  invFun p := (p.1.1,p.2.1,p.2.2.1,p.2.2.2,p.1.2)
  left_inv := by intro p; rfl
  right_inv := by intro p; rfl

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem pairCZ (hQR : Q*R*P=reset π) (hP : rowOne P) (c z : S) :
    grouped (pathWeight π P Q R) (fun p => (C p,Z p)) (c,z) = ENNReal.ofReal (π c*π z) := by
  unfold pathWeight
  rw [show (fun s : PathSpace S => ENNReal.ofReal (path π P Q R (C s) (A s) (M s) (B s) (Z s))) =
        ENNReal.ofReal ∘ pathValue π P Q R from rfl,
    grouped_ofReal (pathValue π P Q R)
      (show ∀ s : PathSpace S, 0 ≤ pathValue π P Q R s from
        fun _ => path_nonneg hπ₀ hP₀ hQ₀ hR₀ _ _ _ _ _),
    real_fibre_of_equiv_of_fst (pathValue π P Q R) permCZ (fun p => (C p,Z p)) (fun _ => rfl)]
  congr 1
  simp only [Fintype.sum_prod_type]
  change (∑ a : S, ∑ x : S, ∑ b : S, path π P Q R c a x b z) = π c * π z
  simp_rw [joint_reset_AC_Z π P Q R hQR]
  change (∀ x : S, ∑ y, P x y = 1) at hP
  simp only [← Finset.sum_mul,← Finset.mul_sum,hP,mul_one]


end ExactPairFibres

def pairLaw (π : S → ℝ) (P : ForgettingClassicalFinitePath.K (S := S)) (j : ℕ) :
    Measure (S × S) := atomMeasure (fun ab => ENNReal.ofReal (π ab.1*(P^j) ab.1 ab.2))

def psi (π : S → ℝ) (P : ForgettingClassicalFinitePath.K (S := S)) (j : ℕ) : ℝ :=
  mutualInfo Prod.fst Prod.snd (pairLaw π P j)

/-- Same canonical stationary lag sequence across the differently
indexed five-point measures: no equality of the whole path laws assumed. -/
theorem stationary_pair_information (π : S → ℝ) (P : ForgettingClassicalFinitePath.K (S := S))
    (m i : ℕ) (hi : i<m) (hπ₀ : ∀ s,0≤π s) (hP₀ : ∀ a b,0≤P a b)
    (hP : rowOne P) (hsP : invariant π P) :
    let Q := P^i
    let R := P^(m-1-i)
    let μ := pathMeasure π P Q R
    mutualInfo A M μ = psi π P i ∧ mutualInfo C M μ = psi π P (i+1) ∧
    mutualInfo M B μ = psi π P (m-1-i) ∧ mutualInfo M Z μ = psi π P (m-i) := by
  dsimp only
  let Q := P^i
  let R := P^(m-1-i)
  let w := pathWeight π P Q R
  have hQ₀ : ∀ a b,0≤Q a b := power_nonneg hP₀ _
  have hR₀ : ∀ a b,0≤R a b := power_nonneg hP₀ _
  have hR := rowOne_pow hP (m-1-i)
  have hsQ := invariant_pow hsP i
  have hn : m-1-i+1=m-i := by omega
  change mutualInfo A M (atomMeasure w) = psi π P i ∧
    mutualInfo C M (atomMeasure w) = psi π P (i+1) ∧
    mutualInfo M B (atomMeasure w) = psi π P (m-1-i) ∧
    mutualInfo M Z (atomMeasure w) = psi π P (m-i)
  refine ⟨?_,?_,?_,?_⟩
  · exact joint_info_of_grouped w _ (pairAM π P Q R hπ₀ hP₀ hQ₀ hR₀ hP hR hsP)
  · apply joint_info_of_grouped w _
    intro a b
    simpa [w,Q,pow_succ'] using pairCM π P Q R hπ₀ hP₀ hQ₀ hR₀ hP hR a b
  · exact joint_info_of_grouped w _ (pairMB π P Q R hπ₀ hP₀ hQ₀ hR₀ hsP hsQ hP)
  · apply joint_info_of_grouped w _
    intro a b
    have hRP : R*P=P^(m-i) := by rw [← hn,pow_succ]
    simpa only [w,hRP] using pairMZ π P Q R hπ₀ hP₀ hQ₀ hR₀ hsP hsQ a b

#print axioms ForgettingClassicalStationaryInfo.joint_info_of_grouped
#print axioms ForgettingClassicalStationaryInfo.stationary_pair_information
end
end ForgettingClassicalStationaryInfo
