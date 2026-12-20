module

public import ForgettingClassicalEndpointContextAtoms

/-! Literal endpoint variance equals the genuine conditional-law binary
posterior variance used by the finite fixed-channel local objective. -/
@[expose] public section

namespace ForgettingClassicalEndpointContextVariance
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
open ForgettingClassicalFinitePath ForgettingClassicalAtomMeasure ForgettingClassicalConditionalContext
open ForgettingClassicalPFRFixedObjective (signCode signCode_range)
open ForgettingClassicalEndpointContextAtoms
noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S]

theorem ctxVar_eq_actual_binary_variance
    (π : S → ℝ) (P Q R : ForgettingClassicalFinitePath.K (S := S))
    (hπ₀ : ∀ s,0≤π s) (hπ : ∑ s,π s=1)
    (hP₀ : ∀ s t,0≤P s t) (hQ₀ : ∀ s t,0≤Q s t) (hR₀ : ∀ s t,0≤R s t)
    (hP : rowOne P) (hQ : rowOne Q) (hR : rowOne R)
    (hQR : Q*R*P=reset π) (hPQ : P*Q*R=reset π)
    (c z : S) (hcz : 0<π c*π z) (readout : S → Bool) :
    let ν := contextLaw π P Q R (c,z)
    let Y := readout ∘ B
    let ω := ForgettingClassicalPFRBinaryEntropy.bias Y
    ForgettingClassicalActualContext.ctxVar π P Q R (signCode ∘ readout) c z =
      (∑ a,ν.real (A ⁻¹' {a})*(ω (ν[|A ⁻¹' {a}]))^2)-(ω ν)^2 := by
  let μ := pathMeasure π P Q R
  let E := context ⁻¹' {(c,z)}
  let ν := contextLaw π P Q R (c,z)
  let Y := readout ∘ B
  let y := signCode ∘ readout
  let K := π c*π z
  let p := fun a => ν.real (A ⁻¹' {a})
  let x := fun a => ForgettingClassicalPFRBinaryEntropy.bias Y (ν[|A ⁻¹' {a}])
  let b := ForgettingClassicalPFRBinaryEntropy.bias Y ν
  let b₀ := ForgettingClassicalActualEndpoint.bias (π z)
    (ForgettingClassicalActualEndpoint.zY π P y z)
  let _ : IsProbabilityMeasure μ := pathMeasure_prob π P Q R hπ₀ hP₀ hQ₀ hR₀ hπ hP hQ hR
  have hmass : μ.real E=K := actual_context_mass π P Q R hπ₀ hP₀ hQ₀ hR₀ hP hQR (c,z)
  have H : (μ E).toReal≠0 := by
    change μ.real E≠0
    rw [hmass]
    exact hcz.ne'
  have hz := ENNReal.toReal_ne_zero.mp H
  let _ : IsProbabilityMeasure ν := cond_isProbabilityMeasure_of_finite hz.1 hz.2
  have hA : Measurable (@A S) := .of_discrete
  have hY : Measurable Y := .of_discrete
  have hp : ∀ a,p a=ForgettingClassicalActualEndpoint.acz π P Q R a c z/K :=
    fun a => context_A_mass π P Q R hπ₀ hP₀ hQ₀ hR₀ hP hQR a c z
  have hx : ∀ a,x a=ForgettingClassicalActualContext.post π P Q R y a c z :=
    fun a => context_A_posterior π P Q R hπ₀ hP₀ hQ₀ hR₀ a c z readout
  have hsum : ∑ a,p a=1 := by
    have T := ForgettingClassicalPFRLatentMarginal.unconditional_set_split
      ν A hA Set.univ MeasurableSet.univ
    simpa [p,Measure.real] using T
  have hmean : ∑ a,p a*x a=b := by
    unfold p x b ForgettingClassicalPFRBinaryEntropy.bias
    have hm (e : Bool) :
        (∑ a,ν.real (A ⁻¹' {a})*((ν[|A ⁻¹' {a}]).map Y).real {e}) =
          (ν.map Y).real {e} := by
      simp only [map_measureReal_apply hY (.singleton e)]
      calc
        _ = ∑ a,ν.real (A ⁻¹' {a} ∩ Y ⁻¹' {e}) := by
          apply Finset.sum_congr rfl
          intro a _
          exact ForgettingClassicalPFRLatentMarginal.real_mass_cond ν (hA (.singleton a))
        _ = _ := ForgettingClassicalPFRLatentMarginal.unconditional_set_split
          ν A hA _ (hY (.singleton e))
    simp only [mul_sub,Finset.sum_sub_distrib,hm true,hm false]
  have hcenter : b=b₀ := by
    rw [← hmean]
    simp only [hp,hx,ForgettingClassicalActualContext.post]
    have hyd : ∀ a,-ForgettingClassicalActualEndpoint.acz π P Q R a c z ≤
        ForgettingClassicalActualEndpoint.aczY π P Q R y a c z ∧
        ForgettingClassicalActualEndpoint.aczY π P Q R y a c z ≤
        ForgettingClassicalActualEndpoint.acz π P Q R a c z :=
      fun a => ForgettingClassicalActualEndpoint.aczY_bounded π P Q R y
        hπ₀ hP₀ hQ₀ hR₀ (fun s => signCode_range (readout s)) a c z
    calc
      _ = ∑ a,ForgettingClassicalActualEndpoint.aczY π P Q R y a c z/K := by
        apply Finset.sum_congr rfl
        intro a _
        have hc := ForgettingClassicalActualEndpoint.bias_cancels (hyd a)
        rw [div_mul_eq_mul_div, hc]
      _ = _ := by
        rw [← Finset.sum_div]
        have T := ForgettingClassicalActualEndpoint.context_bias_is_terminal_bias
          π P Q R y hP hQR hPQ c z hcz.ne'
        rwa [ForgettingClassicalActualEndpoint.cz_reset π P Q R hP hQR,
          ForgettingClassicalActualEndpoint.bias] at T
  change ForgettingClassicalActualContext.ctxVar π P Q R y c z =
    (∑ a,p a*(x a)^2)-b^2
  calc
    _ = ∑ a,p a*(x a-b)^2 := by
      unfold ForgettingClassicalActualContext.ctxVar ForgettingClassicalActualContext.centeredNumerator
        ForgettingClassicalActualEndpoint.bias ForgettingClassicalActualContext.ctxMass
      change (∑ a,ForgettingClassicalActualEndpoint.acz π P Q R a c z*
        (ForgettingClassicalActualContext.post π P Q R y a c z-b₀)^2)/K = _
      rw [Finset.sum_div,hcenter]
      simp only [hp,hx,div_mul_eq_mul_div]
    _ = ∑ a,(p a*(x a)^2-(2*b)*(p a*x a)+p a*b^2) := by
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
        ← Finset.sum_mul,hmean,hsum]
      ring

#print axioms ForgettingClassicalEndpointContextVariance.ctxVar_eq_actual_binary_variance
end
end ForgettingClassicalEndpointContextVariance
