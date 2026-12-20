module

public import CostOfForgettingDefs

public import ForgettingClassicalRetentionIndex

@[expose] public section

namespace ForgettingClassicalStationaryAssembly
open Matrix MeasureTheory ProbabilityTheory Filter Set Finset
open ForgettingClassicalFinitePath ForgettingClassicalAtomMeasure ForgettingClassicalActualScreens
open ForgettingClassicalLiteralRectangle ForgettingClassicalStationaryInfo
  ForgettingClassicalConditionalContext ForgettingClassicalActualContext
  ForgettingClassicalRetentionIndex ForgettingClassicalTwoCuts
open scoped ENNReal BigOperators ProbabilityTheory
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S]
variable {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]


theorem canonical_zero_index (π : S → ℝ) (P : ForgettingClassicalFinitePath.K (S := S))
    (hπ : ∑ a,π a=1) (hπ₀ : ∀ a,0≤π a) :
    psi π P 0=stationaryEntropy π := by
  let w := ENNReal.ofReal ∘ π
  have hw : ∑ a,w a=1 := by
    unfold w Function.comp
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hπ₀ a),hπ]
    simp
  let _ := atomMeasure_prob w hw
  have H := joint_info_of_grouped (X := @id S) (Y := @id S)
    w (fun ab => ENNReal.ofReal (π ab.1*(P^0) ab.1 ab.2))
  have he : ∀ a b, grouped w (fun x : S => (x,x)) (a,b) =
      ENNReal.ofReal (π a*(P^0) a b) := by
    intro a b
    by_cases h : a=b
    · subst b
      have hs : (Finset.univ.filter (fun x : S => (x,x)=(a,a)))={a} := by ext x; simp
      rw [grouped,hs,Finset.sum_singleton]
      simp [w]
    · have hs : (Finset.univ.filter (fun x : S => (x,x)=(a,b)))=∅ := by
        ext x
        simp
        intro ha hb
        exact h (ha.symm.trans hb)
      rw [grouped,hs,Finset.sum_empty]
      simp [h]
  unfold psi pairLaw stationaryEntropy
  rw [← H he,entropy_endpoint_self measurable_id]

theorem canonical_full_reset (π : S → ℝ) (P : ForgettingClassicalFinitePath.K (S := S))
    (m : ℕ) (hπ : ∑ a,π a=1) (hπ₀ : ∀ a,0≤π a) (hreset : P^m=reset π) :
    psi π P m=0 := by
  let w : S × S → ℝ≥0∞ := fun p => ENNReal.ofReal (π p.1*π p.2)
  have hw : ∑ p,w p=1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [show ∀ a b, w (a,b)=ENNReal.ofReal (π a)*ENNReal.ofReal (π b) by
      intro a b; exact ENNReal.ofReal_mul (hπ₀ a)]
    have s : ∑ a,ENNReal.ofReal (π a)=1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hπ₀ a),hπ]
      simp
    simp only [← Finset.mul_sum,s,mul_one]
  let _ := atomMeasure_prob w hw
  have hs : CondIndepFun Prod.fst Prod.snd (fun _ : S × S => ()) (atomMeasure w) := by
    apply stochastic_screen_of_grouped w hw (fun _ => ()) Prod.fst Prod.snd
      measurable_const measurable_fst measurable_snd
      (fun _ a => ENNReal.ofReal (π a)) (fun _ b => ENNReal.ofReal (π b))
    rintro ⟨⟩ a b
    have h : (Finset.univ.filter (fun x : S × S => ((),x.1,x.2)=((),a,b)))={(a,b)} := by
      ext p; rcases p with ⟨x,y⟩; simp
    unfold grouped
    calc
      _ = ∑ x ∈ ({(a,b)} : Finset (S × S)), w x := by
        apply Finset.sum_congr
        · ext x
          rcases x with ⟨u,v⟩
          simp
        · intro x _
          rfl
      _ = _ := by rw [Finset.sum_singleton]; exact ENNReal.ofReal_mul (hπ₀ a)
  rw [condIndepFun_iff,ae_iff_of_countable] at hs
  have hn : ((atomMeasure w).map (fun _ : S × S => ())) {()}≠0 := by
    rw [Measure.map_apply measurable_const (.singleton ())]
    simp
  have hInd : IndepFun Prod.fst Prod.snd (atomMeasure w) := by simpa using hs () hn
  unfold psi pairLaw
  rw [hreset]
  change mutualInfo Prod.fst Prod.snd (atomMeasure w) = 0
  have : FiniteRange (@Prod.fst S S) := ⟨Set.toFinite _⟩
  have : FiniteRange (@Prod.snd S S) := ⟨Set.toFinite _⟩
  exact (mutualInfo_eq_zero (μ := atomMeasure w) (X := @Prod.fst S S)
    (Y := @Prod.snd S S) measurable_fst measurable_snd).mpr hInd

/-- One true paired drop of the actual stationary reset chain, given only
the local two-hop entropy certificate on the literal conditional context.
No abstract paid-cut input or auxiliary stationarity assumption remains. -/
theorem actual_paired_drop_lower
    (π : S → ℝ) (P : ForgettingClassicalFinitePath.K (S := S))
    (m i : ℕ) (hi : i<m) (hπ₀ : ∀ s,0≤π s) (hπ : ∑ s,π s=1)
    (hP₀ : ∀ a b,0≤P a b) (hP : rowOne P) (hsP : invariant π P)
    (hreset : P^m=reset π)
    (f : S → Y) (hf : Measurable f) (g : Y → ℝ)
    (hg : ∀ s,-1≤g (f s) ∧ g (f s)≤1) (hbal : ∑ s,π s*g (f s)=0)
    (cost : ℝ → ℝ) (hConv : ConvexOn ℝ (Icc (0:ℝ) 1) cost)
    (hMono : MonotoneOn cost (Icc (0:ℝ) 1))
    (hLocal : ∀ e : S × S, 0<π e.1*π e.2 →
      let ν := contextLaw π P (P^i) (P^(m-1-i)) e
      2*cost (ctxVar π P (P^i) (P^(m-1-i)) (g ∘ f) e.1 e.2) ≤
        mutualInfo A M ν + mutualInfo M (f ∘ B) ν) :
    2*cost (canonicalRetention π P m (g ∘ f)) ≤
      (psi π P i-psi π P (i+1))+(psi π P (m-1-i)-psi π P (m-i)) := by
  let Q := P^i
  let R := P^(m-1-i)
  let μ := pathMeasure π P Q R
  have hQ₀ : ∀ a b,0≤Q a b := power_nonneg hP₀ _
  have hR₀ : ∀ a b,0≤R a b := power_nonneg hP₀ _
  have hQ : rowOne Q := rowOne_pow hP _
  have hR : rowOne R := rowOne_pow hP _
  let _ := pathMeasure_prob π P Q R hπ₀ hP₀ hQ₀ hR₀ hπ hP hQ hR
  obtain ⟨hQR,hPQ⟩ := reset_products hi hreset
  obtain ⟨hMCA,hMZB,hACZ,hBZC,hAZMC,hBCMZ,_⟩ :=
    actual_stationary_reset_screens π P m i hi hπ₀ hπ hP₀ hP hsP hreset
  obtain ⟨hAM,hCM,hMB,hMZ⟩ := stationary_pair_information π P m i hi hπ₀ hP₀ hP hsP
  have ht := two_cut_identities (μ := μ) (.of_discrete : Measurable (@C S))
    (.of_discrete : Measurable (@A S)) (.of_discrete : Measurable (@M S))
    (.of_discrete : Measurable (@B S)) (.of_discrete : Measurable (@Z S))
    hMCA hMZB hACZ hBZC hAZMC hBCMZ
  have hpay := actual_reset_context_paid_cut π P Q R (g ∘ f)
    hπ₀ hπ hP₀ hQ₀ hR₀ hP hsP hQR hPQ hg hbal cost hConv hMono
      (fun e => mutualInfo A M (contextLaw π P Q R e))
      (fun e => mutualInfo M (f ∘ B) (contextLaw π P Q R e))
      (fun c z h => hLocal (c,z) h)
  rw [actual_retention_independent_of_cut π P m i hi (g ∘ f) hP hsP] at hpay
  change _ ≤ (∑ e,(π e.1*π e.2)*mutualInfo A M (contextLaw π P Q R e))+
    (∑ e,(π e.1*π e.2)*mutualInfo M (f ∘ B) (contextLaw π P Q R e)) at hpay
  rw [← actual_context_cmi_sum π P Q R hπ₀ hπ hP₀ hQ₀ hR₀ hP hQ hR hQR A M,
    ← actual_context_cmi_sum π P Q R hπ₀ hπ hP₀ hQ₀ hR₀ hP hQ hR hQR M (f ∘ B)] at hpay
  have hRead := readout_le (μ := μ) (.of_discrete : Measurable (@M S))
    (.of_discrete : Measurable (@B S)) (.of_discrete : Measurable (@C S))
    (.of_discrete : Measurable (@Z S)) f hf
  calc
    _ ≤ condMutualInfo A M context μ + condMutualInfo M (f ∘ B) context μ := hpay
    _ ≤ condMutualInfo A M context μ + condMutualInfo M B context μ :=
      add_le_add (le_refl _) hRead
    _ = _ := by
      change condMutualInfo A M (fun ω => (C ω,Z ω)) μ +
        condMutualInfo M B (fun ω => (C ω,Z ω)) μ = _
      rw [← ht.1,← ht.2,hAM,hCM,hMB,hMZ]

/-- Global exact classical converse from the actual finite stationary reset
law and the independent local two-hop entropy theorem. No replacement
stationarity, screening, endpoint Jensen, or scalar-telescope hypothesis. -/
theorem classical_converse_from_local
    (π : S → ℝ) (P : ForgettingClassicalFinitePath.K (S := S))
    (m : ℕ) (hπ₀ : ∀ s,0≤π s) (hπ : ∑ s,π s=1)
    (hP₀ : ∀ a b,0≤P a b) (hP : rowOne P) (hsP : invariant π P)
    (hreset : P^m=reset π)
    (f : S → Y) (hf : Measurable f) (g : Y → ℝ)
    (hg : ∀ s,-1≤g (f s) ∧ g (f s)≤1) (hbal : ∑ s,π s*g (f s)=0)
    (cost : ℝ → ℝ) (hConv : ConvexOn ℝ (Icc (0:ℝ) 1) cost)
    (hMono : MonotoneOn cost (Icc (0:ℝ) 1))
    (hLocal : ∀ i<m, ∀ e : S × S, 0<π e.1*π e.2 →
      let ν := contextLaw π P (P^i) (P^(m-1-i)) e
      2*cost (ctxVar π P (P^i) (P^(m-1-i)) (g ∘ f) e.1 e.2) ≤
        mutualInfo A M ν + mutualInfo M (f ∘ B) ν) :
    (m : ℝ)*cost (canonicalRetention π P m (g ∘ f)) ≤ stationaryEntropy π := by
  have H := global_two_cut_telescope (psi π P) m (cost (canonicalRetention π P m (g ∘ f)))
    (fun i hi => actual_paired_drop_lower π P m i hi hπ₀ hπ hP₀ hP hsP hreset
      f hf g hg hbal cost hConv hMono (hLocal i hi))
  rwa [canonical_zero_index π P hπ hπ₀,canonical_full_reset π P m hπ hπ₀ hreset,sub_zero] at H

#print axioms ForgettingClassicalStationaryAssembly.actual_paired_drop_lower
#print axioms ForgettingClassicalStationaryAssembly.classical_converse_from_local
end
end ForgettingClassicalStationaryAssembly
