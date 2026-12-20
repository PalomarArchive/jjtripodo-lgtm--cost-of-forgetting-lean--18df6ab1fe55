module

public import ForgettingClassicalEndpointContextVariance
public import ForgettingClassicalStationaryAssembly
public import ForgettingClassicalEnvelopeExplicit

/-! Full literal probability-to-stationary assembly. The single displayed
additional hypothesis is the pure two-supported finite-table inequality;
there is no assumed local Markov inequality, endpoint variance identity,
screening, measured entropy identity, convexity, or telescope in the
concrete-envelope corollary. Source only, not claimed kernel checked. -/
@[expose] public section

namespace ForgettingClassicalBoolStationary
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
open ForgettingClassicalFinitePath ForgettingClassicalAtomMeasure
  ForgettingClassicalConditionalContext ForgettingClassicalStationaryAssembly
  ForgettingClassicalRetentionIndex
open ForgettingClassicalTwoSupport (fibre positiveSupport)
open ForgettingClassicalFixedChannel (localObjective localObjective_two_support)
open ForgettingClassicalPFRPosteriorVariance (rowKernel rowMass rowKernel_exact)
open ForgettingClassicalPFRPosteriorGrouping (cell)
open ForgettingClassicalPFRBinaryEntropy (bias)
open ForgettingClassicalPFRFixedObjective (signCode signCode_range actual_latent_feasible actual_localObjective_eq)
open ForgettingClassicalEndpointContextVariance (ctxVar_eq_actual_binary_variance)
open ForgettingClassicalBinaryTent (f)
open ForgettingClassicalEnvelopeCurvature (H secantL envelopeCandidate bits entropy_bound_as_bits)
open ForgettingClassicalEnvelopeExplicit (L concrete_lower_envelope)
noncomputable section

/-- The residual pure analytic statement, exactly the output of the
already staged support reduction, with original finite label and output
types retained. In the stationary use, both types equal S. -/
def TwoSupportedTableNonnegative (I U : Type*) [Fintype I] [DecidableEq I] [Fintype U]
    (cost : ℝ → ℝ) : Prop :=
  ∀ (K : I → U → ℝ) (h : I → ℝ) (t : ℝ) (q : I → ℝ),
    (∀ i u,0≤K i u) → (∀ i,∑ u,K i u=1) →
    (∀ i,h i∈Icc (-1:ℝ) 1) →
    q∈fibre h t → (positiveSupport q).card≤2 →
    0≤localObjective K h t f cost q

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S]

theorem classical_bool_from_two_support
    (π : S → ℝ) (P : ForgettingClassicalFinitePath.K (S := S))
    (m : ℕ) (hπ₀ : ∀ s,0≤π s) (hπ : ∑ s,π s=1)
    (hP₀ : ∀ a b,0≤P a b) (hP : rowOne P) (hsP : invariant π P)
    (hreset : P^m=reset π)
    (readout : S → Bool) (hbal : ∑ s,π s*signCode (readout s)=0)
    (cost : ℝ → ℝ) (hC : ConvexOn ℝ (Icc (0:ℝ) 1) cost)
    (hmC : MonotoneOn cost (Icc (0:ℝ) 1))
    (hBinary : TwoSupportedTableNonnegative S S cost) :
    (m : ℝ)*cost (canonicalRetention π P m (signCode ∘ readout)) ≤
      stationaryEntropy π := by
  classical
  have hread : Measurable readout := .of_discrete
  refine classical_converse_from_local π P m hπ₀ hπ hP₀ hP hsP hreset
    readout hread signCode (fun s => signCode_range (readout s)) hbal cost hC hmC ?_
  intro i hi e he
  rcases e with ⟨c,z⟩
  let Q := P^i
  let R := P^(m-1-i)
  let μ := pathMeasure π P Q R
  let D := context ⁻¹' {(c,z)}
  let ν := contextLaw π P Q R (c,z)
  let Y := readout ∘ B
  let w := fun j a : S => ν.real (cell A M a j)
  let h := fun j : S => bias Y (ν[|M ⁻¹' {j}])
  let p := rowMass w
  let K := rowKernel w c
  have hQ₀ := power_nonneg hP₀ i
  have hR₀ := power_nonneg hP₀ (m-1-i)
  have hQ := rowOne_pow hP i
  have hR := rowOne_pow hP (m-1-i)
  have hQR : Q*R*P=reset π := by
    change P^i*P^(m-1-i)*P=_
    rw [← pow_add,← pow_succ]
    rwa [show i+(m-1-i)+1=m by omega]
  have hPQ : P*Q*R=reset π := by
    change P*P^i*P^(m-1-i)=_
    rw [← pow_succ',← pow_add]
    rwa [show i+1+(m-1-i)=m by omega]
  let _ : IsProbabilityMeasure μ := pathMeasure_prob π P Q R hπ₀ hP₀ hQ₀ hR₀ hπ hP hQ hR
  have hD : μ.real D=π c*π z := actual_context_mass π P Q R
    hπ₀ hP₀ hQ₀ hR₀ hP hQR (c,z)
  have hpD : (μ D).toReal≠0 := by
    change μ.real D≠0
    rw [hD]
    exact he.ne'
  have hD0 := ENNReal.toReal_ne_zero.mp hpD
  let _ : IsProbabilityMeasure ν := cond_isProbabilityMeasure_of_finite hD0.1 hD0.2
  have hA : Measurable (@A S) := .of_discrete
  have hM : Measurable (@M S) := .of_discrete
  have hY : Measurable Y := .of_discrete
  have hscreen : CondIndepFun A Y M ν :=
    actual_context_stochastic_local_screen π P m i hi hπ₀ hπ hP₀ hP hsP hreset
      readout hread (c,z)
  obtain ⟨hp,hh⟩ := actual_latent_feasible ν A M Y hA hM hY
  change p∈fibre h (bias Y ν) at hp
  change ∀ j,h j∈Icc (-1:ℝ) 1 at hh
  have hK := rowKernel_exact w (fun _ _ => measureReal_nonneg) c
  obtain ⟨q,hq,hcard,hcost⟩ := localObjective_two_support K h (bias Y ν)
    f cost hK.1 hK.2.1 hh hC hmC p hp
  have he0 := (hBinary K h (bias Y ν) q hK.1 hK.2.1 hh hq hcard).trans hcost
  have hObj := actual_localObjective_eq ν A M Y hA hM hY hscreen c cost
  have hVar := ctxVar_eq_actual_binary_variance π P Q R hπ₀ hπ hP₀ hQ₀ hR₀
    hP hQ hR hQR hPQ c z he readout
  change 2*cost (ForgettingClassicalActualContext.ctxVar π P Q R (signCode ∘ readout) c z) ≤
    mutualInfo A M ν+mutualInfo M Y ν
  change 0≤localObjective (rowKernel w c) h (bias Y ν) f cost (rowMass w) at he0
  change localObjective (rowKernel w c) h (bias Y ν) f cost (rowMass w) =
    mutualInfo A M ν+mutualInfo M Y ν-2*cost
      ((∑ a,ν.real (A ⁻¹' {a})*(bias Y (ν[|A ⁻¹' {a}]))^2)-(bias Y ν)^2) at hObj
  change ForgettingClassicalActualContext.ctxVar π P Q R (signCode ∘ readout) c z =
    (∑ a,ν.real (A ⁻¹' {a})*(bias Y (ν[|A ⁻¹' {a}]))^2)-(bias Y ν)^2 at hVar
  rw [hObj,← hVar] at he0
  linarith

/-- Concrete entropy envelope in nats and bits, with just the remaining
pure analytic binary-table premise for the candidate supplied as input. -/
theorem classical_bool_concrete_from_two_support
    (π : S → ℝ) (P : ForgettingClassicalFinitePath.K (S := S))
    (m : ℕ) (hπ₀ : ∀ s,0≤π s) (hπ : ∑ s,π s=1)
    (hP₀ : ∀ a b,0≤P a b) (hP : rowOne P) (hsP : invariant π P)
    (hreset : P^m=reset π)
    (readout : S → Bool) (hbal : ∑ s,π s*signCode (readout s)=0)
    (hBinary : ∀ θ∈Ioo (0:ℝ) 1,H θ=0 →
      TwoSupportedTableNonnegative S S (envelopeCandidate (θ^4) (secantL θ) L)) :
    ∃ θ∈Ioo (0:ℝ) 1,H θ=0 ∧
      let C := envelopeCandidate (θ^4) (secantL θ) L
      let v := canonicalRetention π P m (signCode ∘ readout)
      (m:ℝ)*C v≤stationaryEntropy π ∧
      (m:ℝ)*bits C v≤stationaryEntropy π/Real.log 2 := by
  obtain ⟨θ,hθ,hroot,_,hProps⟩ := concrete_lower_envelope
  let C := envelopeCandidate (θ^4) (secantL θ) L
  change _ ∧ _ ∧ _ ∧ ConvexOn ℝ (Icc (0:ℝ) 1) C ∧
    MonotoneOn C (Icc (0:ℝ) 1) ∧ _ at hProps
  have hn := classical_bool_from_two_support π P m hπ₀ hπ hP₀ hP hsP hreset
    readout hbal C hProps.2.2.2.1 hProps.2.2.2.2.1 (hBinary θ hθ hroot)
  exact ⟨θ,hθ,hroot,hn,entropy_bound_as_bits C _ _ m hn⟩

#print axioms ForgettingClassicalBoolStationary.classical_bool_from_two_support
#print axioms ForgettingClassicalBoolStationary.classical_bool_concrete_from_two_support
end
end ForgettingClassicalBoolStationary
