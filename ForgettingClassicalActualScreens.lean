module

public import ForgettingClassicalLiteralRectangle

@[expose] public section

namespace ForgettingClassicalActualScreens
open Matrix MeasureTheory ProbabilityTheory Filter Set
open ForgettingClassicalFinitePath ForgettingClassicalAtomMeasure ForgettingClassicalLiteralRectangle
open scoped ENNReal BigOperators
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S]

/-- Actual finite fibre sum by a coordinate permutation. No generic
measure disintegration lemma or independence assumption. -/
theorem real_fibre_of_equiv {D T J : Type*} [Fintype D] [Fintype T] [Fintype J]
    [DecidableEq T] (w : D → ℝ) (e : D ≃ T × J) (t : T) :
    (∑ x ∈ Finset.univ.filter (fun x => (e x).1=t),w x) =
      ∑ j,w (e.symm (t,j)) := by
  rw [Finset.sum_filter]
  calc
    _ = ∑ v : T × J, if v.1=t then w (e.symm v) else 0 := by
      apply Fintype.sum_equiv e
      intro v
      simp
    _ = _ := by
      rw [Fintype.sum_prod_type]
      have hf (x : T) : (∑ y : J, if x = t then w (e.symm (x,y)) else 0) =
          if x = t then ∑ y : J, w (e.symm (x,y)) else 0 := by
        by_cases h : x = t <;> simp [h]
      simp_rw [hf]
      exact Fintype.sum_ite_eq' t (fun x : T => ∑ y : J, w (e.symm (x,y)))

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


variable (π : S → ℝ) (P Q R : ForgettingClassicalFinitePath.K (S := S))

def pathValue (s : PathSpace S) : ℝ := path π P Q R (C s) (A s) (M s) (B s) (Z s)

section
variable (hπ₀ : ∀ s,0≤π s) (hP₀ : ∀ s t,0≤P s t)
  (hQ₀ : ∀ s t,0≤Q s t) (hR₀ : ∀ s t,0≤R s t)
include hπ₀ hP₀ hQ₀ hR₀
omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem hpos : ∀ s,0≤pathValue π P Q R s :=
  fun _ => path_nonneg hπ₀ hP₀ hQ₀ hR₀ _ _ _ _ _


def permMCA : PathSpace S ≃ (S × S × S) × (S × S) where
  toFun p := ((A p,M p,C p),(B p,Z p))
  invFun := fun ⟨⟨a,x,c⟩,b,z⟩ => (c,a,x,b,z)
  left_inv := by rintro ⟨c,a,x,b,z⟩; rfl
  right_inv := by rintro ⟨⟨a,x,c⟩,b,z⟩; rfl

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem groupMCA (hP : rowOne P) (hR : rowOne R) (c a x : S) :
    grouped (pathWeight π P Q R) (fun p => (A p,M p,C p)) (a,x,c) =
      ENNReal.ofReal (π c*P c a) * ENNReal.ofReal (Q a x) := by
  unfold pathWeight
  rw [show (fun s : PathSpace S => ENNReal.ofReal (path π P Q R (C s) (A s) (M s) (B s) (Z s))) =
      ENNReal.ofReal ∘ pathValue π P Q R from rfl]
  rw [grouped_ofReal _ (hpos π P Q R hπ₀ hP₀ hQ₀ hR₀),
    real_fibre_of_equiv_of_fst (pathValue π P Q R) permMCA (fun p => (A p,M p,C p)) (fun _ => rfl)]
  have hL : 0≤π c*P c a := mul_nonneg (hπ₀ c) (hP₀ c a)
  rw [← ENNReal.ofReal_mul hL]
  congr 1
  rw [Fintype.sum_prod_type]
  simpa [permMCA,pathValue,C,A,M,B,Z] using screen_M_C_given_A π P Q R hP hR c a x

def permMZB : PathSpace S ≃ (S × S × S) × (S × S) where
  toFun p := ((B p,M p,Z p),(A p,C p))
  invFun := fun ⟨⟨b,x,z⟩,a,c⟩ => (c,a,x,b,z)
  left_inv := by rintro ⟨c,a,x,b,z⟩; rfl
  right_inv := by rintro ⟨⟨b,x,z⟩,a,c⟩; rfl

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem groupMZB (hsP : invariant π P) (hsQ : invariant π Q) (x b z : S) :
    grouped (pathWeight π P Q R) (fun p => (B p,M p,Z p)) (b,x,z) =
      ENNReal.ofReal (π x*R x b) * ENNReal.ofReal (P b z) := by
  unfold pathWeight
  rw [show (fun s : PathSpace S => ENNReal.ofReal (path π P Q R (C s) (A s) (M s) (B s) (Z s))) =
      ENNReal.ofReal ∘ pathValue π P Q R from rfl]
  rw [grouped_ofReal _ (hpos π P Q R hπ₀ hP₀ hQ₀ hR₀),
    real_fibre_of_equiv_of_fst (pathValue π P Q R) permMZB (fun p => (B p,M p,Z p)) (fun _ => rfl)]
  have hL : 0≤π x*R x b := mul_nonneg (hπ₀ x) (hR₀ x b)
  rw [← ENNReal.ofReal_mul hL]
  congr 1
  rw [Fintype.sum_prod_type]
  simpa [permMZB,pathValue,C,A,M,B,Z] using screen_M_Z_given_B π P Q R hsP hsQ x b z

def permAZMC : PathSpace S ≃ ((S × S) × S × S) × (S) where
  toFun p := (((M p,C p),A p,Z p),B p)
  invFun := fun p => (p.1.1.2,p.1.2.1,p.1.1.1,p.2,p.1.2.2)
  left_inv := by rintro ⟨c,a,x,b,z⟩; rfl
  right_inv := by intro p; rfl

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem groupAZMC  (c a x z : S) :
    grouped (pathWeight π P Q R) (fun p => ((M p,C p),A p,Z p)) ((x,c),a,z) =
      ENNReal.ofReal (π c*P c a*Q a x) * ENNReal.ofReal ((R*P) x z) := by
  unfold pathWeight
  rw [show (fun s : PathSpace S => ENNReal.ofReal (path π P Q R (C s) (A s) (M s) (B s) (Z s))) =
      ENNReal.ofReal ∘ pathValue π P Q R from rfl]
  rw [grouped_ofReal _ (hpos π P Q R hπ₀ hP₀ hQ₀ hR₀),
    real_fibre_of_equiv_of_fst (pathValue π P Q R) permAZMC (fun p => ((M p,C p),A p,Z p)) (fun _ => rfl)]
  have hL : 0≤π c*P c a*Q a x := mul_nonneg (mul_nonneg (hπ₀ c) (hP₀ c a)) (hQ₀ a x)
  rw [← ENNReal.ofReal_mul hL]
  congr 1
  
  simpa [permAZMC,pathValue,C,A,M,B,Z] using screen_A_Z_given_MC π P Q R c a x z

def permBCMZ : PathSpace S ≃ ((S × S) × S × S) × (S) where
  toFun p := (((M p,Z p),B p,C p),A p)
  invFun := fun p => (p.1.2.2,p.2,p.1.1.1,p.1.2.1,p.1.1.2)
  left_inv := by rintro ⟨c,a,x,b,z⟩; rfl
  right_inv := by intro p; rfl

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem groupBCMZ  (c x b z : S) :
    grouped (pathWeight π P Q R) (fun p => ((M p,Z p),B p,C p)) ((x,z),b,c) =
      ENNReal.ofReal (π c*(P*Q) c x) * ENNReal.ofReal (R x b*P b z) := by
  unfold pathWeight
  rw [show (fun s : PathSpace S => ENNReal.ofReal (path π P Q R (C s) (A s) (M s) (B s) (Z s))) =
      ENNReal.ofReal ∘ pathValue π P Q R from rfl]
  rw [grouped_ofReal _ (hpos π P Q R hπ₀ hP₀ hQ₀ hR₀),
    real_fibre_of_equiv_of_fst (pathValue π P Q R) permBCMZ (fun p => ((M p,Z p),B p,C p)) (fun _ => rfl)]
  have hL : 0≤π c*(P*Q) c x := by
    apply mul_nonneg (hπ₀ c)
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hP₀ _ _) (hQ₀ _ _))
  rw [← ENNReal.ofReal_mul hL]
  congr 1
  
  simpa [permBCMZ,pathValue,C,A,M,B,Z] using screen_B_C_given_MZ π P Q R c x b z

def permACZ : PathSpace S ≃ (Unit × (S × S) × S) × (S × S) where
  toFun p := (((),(A p,C p),Z p),(M p,B p))
  invFun := fun p => (p.1.2.1.2,p.1.2.1.1,p.2.1,p.2.2,p.1.2.2)
  left_inv := by rintro ⟨c,a,x,b,z⟩; rfl
  right_inv := by rintro ⟨⟨u,a,z⟩,x,b⟩; cases u; rfl

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem groupACZ (hQR : Q*R*P=reset π) (c a z : S) :
    grouped (pathWeight π P Q R) (fun p => (((),(A p,C p),Z p) : Unit × (S × S) × S)) ((),(a,c),z) =
      ENNReal.ofReal (π c*P c a) * ENNReal.ofReal (π z) := by
  unfold pathWeight
  rw [show (fun s : PathSpace S => ENNReal.ofReal (path π P Q R (C s) (A s) (M s) (B s) (Z s))) =
      ENNReal.ofReal ∘ pathValue π P Q R from rfl]
  rw [grouped_ofReal _ (hpos π P Q R hπ₀ hP₀ hQ₀ hR₀),
    real_fibre_of_equiv_of_fst (pathValue π P Q R) permACZ (fun p => (((),(A p,C p),Z p) : Unit × (S × S) × S)) (fun _ => rfl)]
  have hL : 0≤π c*P c a := mul_nonneg (hπ₀ c) (hP₀ c a)
  rw [← ENNReal.ofReal_mul hL]
  congr 1
  rw [Fintype.sum_prod_type]
  simpa [permACZ,pathValue,C,A,M,B,Z] using joint_reset_AC_Z π P Q R hQR c a z

def permBZC : PathSpace S ≃ (Unit × (S × S) × S) × (S × S) where
  toFun p := (((),(B p,Z p),C p),(A p,M p))
  invFun := fun p => (p.1.2.2,p.2.1,p.2.2,p.1.2.1.1,p.1.2.1.2)
  left_inv := by rintro ⟨c,a,x,b,z⟩; rfl
  right_inv := by rintro ⟨⟨u,b,c⟩,a,x⟩; cases u; rfl

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem groupBZC (hPQ : P*Q*R=reset π) (c b z : S) :
    grouped (pathWeight π P Q R) (fun p => (((),(B p,Z p),C p) : Unit × (S × S) × S)) ((),(b,z),c) =
      ENNReal.ofReal (π c) * ENNReal.ofReal (π b*P b z) := by
  unfold pathWeight
  rw [show (fun s : PathSpace S => ENNReal.ofReal (path π P Q R (C s) (A s) (M s) (B s) (Z s))) =
      ENNReal.ofReal ∘ pathValue π P Q R from rfl]
  rw [grouped_ofReal _ (hpos π P Q R hπ₀ hP₀ hQ₀ hR₀),
    real_fibre_of_equiv_of_fst (pathValue π P Q R) permBZC (fun p => (((),(B p,Z p),C p) : Unit × (S × S) × S)) (fun _ => rfl)]
  have hL : 0≤π c := hπ₀ c
  rw [← ENNReal.ofReal_mul hL]
  congr 1
  rw [Fintype.sum_prod_type]
  simpa [permBZC,pathValue,C,A,M,B,Z] using joint_reset_BZ_C π P Q R hPQ c b z

def permABMCZ : PathSpace S ≃ ((S × S × S) × S × S) × (Unit) where
  toFun p := ((((M p,C p,Z p),A p,B p) : (S × S × S) × S × S),())
  invFun := fun ⟨⟨⟨x,c,z⟩,a,b⟩,⟨⟩⟩ => (c,a,x,b,z)
  left_inv := by rintro ⟨c,a,x,b,z⟩; rfl
  right_inv := by rintro ⟨⟨⟨x,c,z⟩,a,b⟩,⟨⟩⟩; rfl

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem groupABMCZ  (c a x b z : S) :
    grouped (pathWeight π P Q R) (fun p => ((M p,C p,Z p),A p,B p)) ((x,c,z),a,b) =
      ENNReal.ofReal (π c*P c a*Q a x) * ENNReal.ofReal (R x b*P b z) := by
  unfold pathWeight
  rw [show (fun s : PathSpace S => ENNReal.ofReal (path π P Q R (C s) (A s) (M s) (B s) (Z s))) =
      ENNReal.ofReal ∘ pathValue π P Q R from rfl]
  rw [grouped_ofReal _ (hpos π P Q R hπ₀ hP₀ hQ₀ hR₀),
    real_fibre_of_equiv_of_fst (pathValue π P Q R) permABMCZ (fun p => ((M p,C p,Z p),A p,B p)) (fun _ => rfl)]
  have hL : 0≤π c*P c a*Q a x := mul_nonneg (mul_nonneg (hπ₀ c) (hP₀ c a)) (hQ₀ a x)
  rw [← ENNReal.ofReal_mul hL]
  congr 1
  
  simp [permABMCZ,pathValue,path,C,A,M,B,Z]
  ring

end

private theorem independent_of_unit_context {D F G : Type*}
    [MeasurableSpace D] [MeasurableSpace F] [MeasurableSpace G]
    {μ : Measure D} [IsProbabilityMeasure μ] {X : D → F} {Y : D → G}
    (h : CondIndepFun X Y (fun _ => ()) μ) : IndepFun X Y μ := by
  rw [condIndepFun_iff, ae_iff_of_countable] at h
  have h1 : (μ.map (fun _ : D => ())) {()} ≠ 0 := by
    rw [Measure.map_apply measurable_const (.singleton ())]
    simp
  simpa using h () h1


private theorem grouped_classical_of_eq {D V : Type*} [Fintype D] [d : DecidableEq V]
    {w : D → ℝ≥0∞} {f : D → V} {v : V} {z : ℝ≥0∞}
    (h : grouped w f v = z) : @grouped D V _ w (Classical.decEq V) f v = z := by
  rw [Subsingleton.elim (Classical.decEq V) d]
  exact h

/-- These are actual stochastic screening/joint independence theorems of
the explicitly constructed path measure, not premises of the telescope. -/
theorem actual_stationary_reset_screens (π : S → ℝ)
    (P : ForgettingClassicalFinitePath.K (S := S))
    (m i : ℕ) (hi : i<m) (hπ₀ : ∀ s,0≤π s) (hπ : ∑ s,π s=1)
    (hP₀ : ∀ s t,0≤P s t) (hP : rowOne P) (hsP : invariant π P)
    (hreset : P^m=reset π) :
    let Q : ForgettingClassicalFinitePath.K (S := S) := P^i
    let R : ForgettingClassicalFinitePath.K (S := S) := P^(m-1-i)
    let μ := pathMeasure π P Q R
    CondIndepFun M C A μ ∧ CondIndepFun M Z B μ ∧
      IndepFun (fun s => (A s,C s)) Z μ ∧
      IndepFun (fun s => (B s,Z s)) C μ ∧
      CondIndepFun A Z (fun s => (M s,C s)) μ ∧
      CondIndepFun B C (fun s => (M s,Z s)) μ ∧
      CondIndepFun A B (fun s => (M s,C s,Z s)) μ := by
  dsimp only
  let Q : ForgettingClassicalFinitePath.K (S := S) := P^i
  let R : ForgettingClassicalFinitePath.K (S := S) := P^(m-1-i)
  let w := pathWeight π P Q R
  have hQ₀ : ∀ s t,0≤Q s t := power_nonneg hP₀ _
  have hR₀ : ∀ s t,0≤R s t := power_nonneg hP₀ _
  have hQ : rowOne Q := rowOne_pow hP _
  have hR : rowOne R := rowOne_pow hP _
  have hsQ : invariant π Q := invariant_pow hsP _
  obtain ⟨hQR,hPQ⟩ := reset_products hi hreset
  let hprob : IsProbabilityMeasure (atomMeasure w) :=
    pathMeasure_prob π P Q R hπ₀ hP₀ hQ₀ hR₀ hπ hP hQ hR
  have hw : ∑ s,w s=1 := by
    have H := atomMeasure_apply w Set.univ MeasurableSet.univ
    simpa using H.symm
  change CondIndepFun M C A (atomMeasure w) ∧ CondIndepFun M Z B (atomMeasure w) ∧
      IndepFun (fun s => (A s,C s)) Z (atomMeasure w) ∧
      IndepFun (fun s => (B s,Z s)) C (atomMeasure w) ∧
      CondIndepFun A Z (fun s => (M s,C s)) (atomMeasure w) ∧
      CondIndepFun B C (fun s => (M s,Z s)) (atomMeasure w) ∧
      CondIndepFun A B (fun s => (M s,C s,Z s)) (atomMeasure w)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · apply stochastic_screen_of_grouped w hw A M C .of_discrete .of_discrete .of_discrete
      (fun a x => ENNReal.ofReal (Q a x)) (fun a c => ENNReal.ofReal (π c*P c a))
    intro a x c
    simpa [w,mul_comm] using grouped_classical_of_eq (groupMCA π P Q R hπ₀ hP₀ hQ₀ hR₀ hP hR c a x)
  · apply stochastic_screen_of_grouped w hw B M Z .of_discrete .of_discrete .of_discrete
      (fun b x => ENNReal.ofReal (π x*R x b)) (fun b z => ENNReal.ofReal (P b z))
    intro b x z
    exact grouped_classical_of_eq (groupMZB π P Q R hπ₀ hP₀ hQ₀ hR₀ hsP hsQ x b z)
  · apply independent_of_unit_context
    apply stochastic_screen_of_grouped w hw (fun _ => ()) (fun s => (A s,C s)) Z
      .of_discrete .of_discrete .of_discrete
      (fun _ ac => ENNReal.ofReal (π ac.2*P ac.2 ac.1)) (fun _ z => ENNReal.ofReal (π z))
    rintro ⟨⟩ ⟨a,c⟩ z
    exact grouped_classical_of_eq (groupACZ π P Q R hπ₀ hP₀ hQ₀ hR₀ hQR c a z)
  · apply independent_of_unit_context
    apply stochastic_screen_of_grouped w hw (fun _ => ()) (fun s => (B s,Z s)) C
      .of_discrete .of_discrete .of_discrete
      (fun _ bz => ENNReal.ofReal (π bz.1*P bz.1 bz.2)) (fun _ c => ENNReal.ofReal (π c))
    rintro ⟨⟩ ⟨b,z⟩ c
    simpa [w,mul_comm] using grouped_classical_of_eq (groupBZC π P Q R hπ₀ hP₀ hQ₀ hR₀ hPQ c b z)
  · apply stochastic_screen_of_grouped w hw (fun s => (M s,C s)) A Z
      .of_discrete .of_discrete .of_discrete
      (fun xc a => ENNReal.ofReal (π xc.2*P xc.2 a*Q a xc.1))
      (fun xc z => ENNReal.ofReal ((R*P) xc.1 z))
    rintro ⟨x,c⟩ a z
    exact grouped_classical_of_eq (groupAZMC π P Q R hπ₀ hP₀ hQ₀ hR₀ c a x z)
  · apply stochastic_screen_of_grouped w hw (fun s => (M s,Z s)) B C
      .of_discrete .of_discrete .of_discrete
      (fun xz b => ENNReal.ofReal (R xz.1 b*P b xz.2))
      (fun xz c => ENNReal.ofReal (π c*(P*Q) c xz.1))
    rintro ⟨x,z⟩ b c
    simpa [w,mul_comm] using grouped_classical_of_eq (groupBCMZ π P Q R hπ₀ hP₀ hQ₀ hR₀ c x b z)
  · apply stochastic_screen_of_grouped w hw (fun s => (M s,C s,Z s)) A B
      .of_discrete .of_discrete .of_discrete
      (fun xcz a => ENNReal.ofReal (π xcz.2.1*P xcz.2.1 a*Q a xcz.1))
      (fun xcz b => ENNReal.ofReal (R xcz.1 b*P b xcz.2.2))
    rintro ⟨x,c,z⟩ a b
    exact grouped_classical_of_eq (groupABMCZ π P Q R hπ₀ hP₀ hQ₀ hR₀ c a x b z)

#print axioms ForgettingClassicalActualScreens.actual_stationary_reset_screens
#print axioms ForgettingClassicalActualScreens.real_fibre_of_equiv
#print axioms ForgettingClassicalActualScreens.groupMCA
#print axioms ForgettingClassicalActualScreens.groupMZB
#print axioms ForgettingClassicalActualScreens.groupAZMC
#print axioms ForgettingClassicalActualScreens.groupBCMZ
#print axioms ForgettingClassicalActualScreens.groupACZ
#print axioms ForgettingClassicalActualScreens.groupBZC
#print axioms ForgettingClassicalActualScreens.groupABMCZ
end
end ForgettingClassicalActualScreens
