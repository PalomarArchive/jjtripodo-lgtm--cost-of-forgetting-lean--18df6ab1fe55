module

public import PFR.ForMathlib.Entropy.Basic
public import ForgettingClassicalBinaryTent

/-! Literal binary conditional entropy and MI, in nats. Zero conditioning
masses are excluded before using their row's probability normalization. -/
@[expose] public section

namespace ForgettingClassicalPFRBinaryEntropy
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators ProbabilityTheory
open ForgettingClassicalBinaryTent (f)
noncomputable section

theorem binary_mass_entropy {p q : ℝ}
    (hp : 0≤p) (hq : 0≤q) (hpq : p+q=1) :
    Real.negMulLog p+Real.negMulLog q=Real.log 2-f (p-q) := by
  rcases hp.eq_or_lt with h | hp'
  · have e : p=0 := h.symm
    have e' : q=1 := by linarith
    norm_num [e,e',f,Real.negMulLog]
  rcases hq.eq_or_lt with h | hq'
  · have e : q=0 := h.symm
    have e' : p=1 := by linarith
    norm_num [e,e',f,Real.negMulLog]
  unfold f Real.negMulLog
  rw [show 1+(p-q)=2*p by linarith,show 1-(p-q)=2*q by linarith,
    Real.log_mul (by norm_num : (2 : ℝ)≠0) hp'.ne',
    Real.log_mul (by norm_num : (2 : ℝ)≠0) hq'.ne']
  calc
    -p*Real.log p + -q*Real.log q =
        (p+q)*Real.log 2-(2*p*(Real.log 2+Real.log p)+2*q*(Real.log 2+Real.log q))/2 := by ring
    _ = _ := by rw [hpq,one_mul]

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  [Fintype T] [MeasurableSingletonClass T]

/-- Positive sign means Bool.true; this uses the actual map measure, even
on zero-probability source atoms. -/
def bias (Y : Ω → Bool) (μ : Measure Ω) : ℝ :=
  (μ.map Y).real {true}-(μ.map Y).real {false}

theorem entropy_bool (Y : Ω → Bool) (hY : Measurable Y)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    entropy Y μ = Real.log 2-f (bias Y μ) := by
  let ν := μ.map Y
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hsum : ν.real {true}+ν.real {false}=1 := by
    have h := (sum_measureReal_singleton (μ := ν) (s := Finset.univ))
    have hwhole : ν.real Set.univ = 1 := by rw [Measure.real, measure_univ, ENNReal.toReal_one]
    rw [Finset.coe_univ, hwhole] at h
    simpa only [Fintype.sum_bool,add_comm] using h
  rw [entropy_eq_sum,tsum_fintype,Fintype.sum_bool]
  simpa only [bias,ν,add_comm] using
    (binary_mass_entropy (p := ν.real {true}) (q := ν.real {false})
      measureReal_nonneg measureReal_nonneg hsum)

theorem condEntropy_bool (Y : Ω → Bool) (Z : Ω → T)
    (hY : Measurable Y) (hZ : Measurable Z) (μ : Measure Ω)
    [IsFiniteMeasure μ] :
    condEntropy Y Z μ =
      ∑ z, μ.real (Z ⁻¹' {z})*(Real.log 2-f (bias Y (μ[|Z ⁻¹' {z}]))) := by
  rw [condEntropy_eq_sum_fintype Y Z μ hZ]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hp : μ.real (Z ⁻¹' {z})=0
  · simp [hp]
  · have H := ENNReal.toReal_ne_zero.mp hp
    have : IsProbabilityMeasure (μ[| Z ⁻¹' {z}]) :=
      cond_isProbabilityMeasure_of_finite H.1 H.2
    rw [entropy_bool Y hY]

/-- Direct finite first/second binary mutual-information identity, before
a context's masses are expanded as matrix powers. -/
theorem mutualInfo_bool (Z : Ω → T) (Y : Ω → Bool)
    (hZ : Measurable Z) (hY : Measurable Y) (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    mutualInfo Z Y μ =
      (∑ z, μ.real (Z ⁻¹' {z})*f (bias Y (μ[|Z ⁻¹' {z}]))) - f (bias Y μ) := by
  rw [mutualInfo_eq_entropy_sub_condEntropy' hZ hY μ,
    entropy_bool Y hY,condEntropy_bool Y Z hY hZ]
  let ν := μ.map Z
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have hweights : ∑ z,μ.real (Z ⁻¹' {z})=1 := by
    simp_rw [← map_measureReal_apply hZ (.singleton _)]
    simp [ν]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,hweights,one_mul]
  ring

#print axioms ForgettingClassicalPFRBinaryEntropy.binary_mass_entropy
#print axioms ForgettingClassicalPFRBinaryEntropy.entropy_bool
#print axioms ForgettingClassicalPFRBinaryEntropy.condEntropy_bool
#print axioms ForgettingClassicalPFRBinaryEntropy.mutualInfo_bool
end
end ForgettingClassicalPFRBinaryEntropy
