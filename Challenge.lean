module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Finite stationary and tracial reset converses. The definitions below expose
the original proof's exact cost, entropy, and process normalizations. -/
@[expose] public section
open Set MeasureTheory Matrix
open scoped ENNReal BigOperators Matrix ComplexOrder

noncomputable section

namespace ProbabilityTheory
section
variable {S : Type*} [MeasurableSpace S]
/-- PFR's normalized entropy of a measure; spelled out, not imported. -/
def measureEntropy (μ : Measure S := by volume_tac) : ℝ :=
  ∑' s, Real.negMulLog (((μ Set.univ)⁻¹ • μ).real {s})
end
/-- Entropy of the pushforward of a measure by a random variable. -/
def entropy {Ω S : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S]
    (X : Ω → S) (μ : Measure Ω := by volume_tac) :=
  measureEntropy (μ.map X)
end ProbabilityTheory

namespace ForgettingClassicalAtomMeasure
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S]
/-- Atomic measure with the supplied nonnegative extended-real weights. -/
def atomMeasure (w : S → ℝ≥0∞) : Measure S :=
  Measure.sum (fun s => w s • Measure.dirac s)
end ForgettingClassicalAtomMeasure

namespace ForgettingClassicalFinitePath
variable {S : Type*} [Fintype S] [DecidableEq S]
/-- Finite Markov table, indexed by source and target states. -/
abbrev K := Matrix S S ℝ
/-- Every row has total weight one. -/
def rowOne (P : K (S := S)) : Prop := ∀ x, ∑ y, P x y=1
/-- The distribution is stationary for this Markov table. -/
def invariant (π : S → ℝ) (P : K (S := S)) : Prop := ∀ y, ∑ x, π x*P x y=π y
/-- The transition table that sends every state to the given law. -/
def reset (π : S → ℝ) : K (S := S) := fun _ y => π y
end ForgettingClassicalFinitePath

namespace ForgettingClassicalPFRFixedObjective
/-- Balanced-sign coding convention: false is −1 and true is +1. -/
def signCode (b : Bool) : ℝ := if b then 1 else -1
end ForgettingClassicalPFRFixedObjective

namespace ForgettingClassicalRetentionIndex
variable {S : Type*} [Fintype S] [DecidableEq S]
/-- One table's expected readout at its source state. -/
def outputMean (T : ForgettingClassicalFinitePath.K (S := S)) (y : S → ℝ) (a : S) : ℝ :=
  ∑ b,T a b*y b
/-- Stationary second moment of the readout after the predecessor number of steps. -/
def canonicalRetention (π : S → ℝ) (P : ForgettingClassicalFinitePath.K (S := S))
    (m : ℕ) (y : S → ℝ) : ℝ :=
  ∑ a,π a*(outputMean (P^(m-1)) y a)^2
end ForgettingClassicalRetentionIndex

namespace ForgettingClassicalStationaryAssembly
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S]
/-- Entropy in nats of the stationary law represented by an atomic measure. -/
def stationaryEntropy (π : S → ℝ) : ℝ :=
  ProbabilityTheory.entropy id (ForgettingClassicalAtomMeasure.atomMeasure (ENNReal.ofReal ∘ π))
end ForgettingClassicalStationaryAssembly

namespace ForgettingClassicalBinaryTent
/-- Binary information cost in natural logarithms relative to the fair sign. -/
def f (x : ℝ) : ℝ :=
  ((1+x)*Real.log (1+x)+(1-x)*Real.log (1-x))/2
/-- Inverse hyperbolic tangent on the interior sign interval. -/
def g (x : ℝ) : ℝ := (Real.log (1+x)-Real.log (1-x))/2
end ForgettingClassicalBinaryTent

namespace ForgettingClassicalEnvelopeCurvature
open ForgettingClassicalBinaryTent
/-- Stationarity equation for the splice of the convex cost. -/
def H (s : ℝ) := s*g s-4*f s
/-- Slope of the cost secant from zero to the splice point. -/
def secantL (s : ℝ) := f s/s^4
/-- Zero to the left of cut, and the given remainder to its right. -/
def flatExtend (cut : ℝ) (D : ℝ → ℝ) (x : ℝ) : ℝ := if x≤cut then 0 else D x
/-- A line plus its zero-extended nonlinear remainder. -/
def envelopeCandidate (cut slope : ℝ) (L : ℝ → ℝ) (x : ℝ) : ℝ :=
  slope*x+flatExtend cut (fun y => L y-slope*y) x
/-- Cost in bits, obtained by dividing the cost in nats by log 2. -/
def bits (C : ℝ → ℝ) (v : ℝ) := C v / Real.log 2
end ForgettingClassicalEnvelopeCurvature

namespace ForgettingClassicalEnvelopeExplicit
open ForgettingClassicalBinaryTent
/-- Nonnegative fourth root (two real square roots). -/
def fourthRoot (v : ℝ) : ℝ := Real.sqrt (Real.sqrt v)
/-- Unconvexified sign cost at the fourth root of retention. -/
def L (v : ℝ) : ℝ := f (fourthRoot v)
end ForgettingClassicalEnvelopeExplicit

namespace ForgettingQuantum
/-- Iterate the indicated linear map, with the identity at time zero. -/
def replay {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (L : V →ₗ[R] V) : ℕ → V →ₗ[R] V
  | 0 => LinearMap.id
  | n + 1 => L.comp (replay L n)
namespace KrausFrenkelProof
/-- Kraus output by summing the sandwich terms. -/
def forward {N M K : Type*} [Fintype N] [Fintype K]
    (F : K → Matrix M N ℂ) (A : Matrix N N ℂ) : Matrix M M ℂ :=
  ∑ a, F a * A * (F a)ᴴ
end KrausFrenkelProof
namespace ChoiStateProof
open KrausFrenkelProof
/-- Scalar linearity needed to expose the exact Kraus linear map. -/
theorem forward_smul {N M J : Type*} [Fintype N] [Fintype J]
    (F : J → Matrix M N ℂ) (A : Matrix N N ℂ) (c : ℂ) :
    forward F (c • A) = c • forward F A := by
  unfold forward
  simp only [Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
end ChoiStateProof
namespace PhysicalSpectralTestsProof
open KrausFrenkelProof ChoiStateProof
/-- The Kraus output map equipped with complex linearity. -/
def forwardComplexLinear {N K : Type*} [Fintype N] [Fintype K]
    (F : K → Matrix N N ℂ) : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ where
  toFun := forward F
  map_add' := fun A B => by
    simp [forward,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' := fun c A => forward_smul F A c
end PhysicalSpectralTestsProof
namespace KrausReplayProof
open PhysicalSpectralTestsProof
/-- Adjoint each Kraus operator for observable evolution. -/
abbrev rev {N K : Type*} (F : K → Matrix N N ℂ) := fun a => (F a)ᴴ
/-- Repeated action of the fixed Kraus channel on a matrix. -/
abbrev iterateK {N K : Type*} [Fintype N] [Fintype K]
    (F : K → Matrix N N ℂ) := replay (forwardComplexLinear F)
end KrausReplayProof
namespace ProcessTwoCutProof
/-- Reciprocal dimension, the scalar factor of the tracial state. -/
def rateCut {N : Type*} [Fintype N] : ℝ := 1/(Fintype.card N:ℝ)
end ProcessTwoCutProof
end ForgettingQuantum

namespace ForgettingClassicalConcreteConverse
open ForgettingClassicalFinitePath ForgettingClassicalStationaryAssembly
open ForgettingClassicalPFRFixedObjective ForgettingClassicalRetentionIndex
open ForgettingClassicalEnvelopeCurvature ForgettingClassicalEnvelopeExplicit
/-- Finite classical converse, in nats and bits. -/
theorem classical_full_reset_bound
    {S : Type} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S]
    (π : S → ℝ) (P : ForgettingClassicalFinitePath.K (S := S))
    (m : ℕ) (hπ₀ : ∀ s,0≤π s) (hπ : ∑ s,π s=1)
    (hP₀ : ∀ a b,0≤P a b) (hP : rowOne P) (hsP : invariant π P)
    (hreset : P^m=reset π)
    (readout : S → Bool) (hbal : ∑ s,π s*signCode (readout s)=0) :
    ∃ θ∈Ioo (0:ℝ) 1,H θ=0 ∧
      let C := envelopeCandidate (θ^4) (secantL θ) L
      let v := canonicalRetention π P m (signCode ∘ readout)
      (m:ℝ)*C v≤stationaryEntropy π ∧
      (m:ℝ)*bits C v≤stationaryEntropy π/Real.log 2 := by
  sorry
end ForgettingClassicalConcreteConverse

namespace ForgettingQuantum
namespace PhysicalRate
open KrausReplayProof ProcessTwoCutProof
open ForgettingClassicalEnvelopeCurvature ForgettingClassicalEnvelopeExplicit
/-- Finite tracial quantum converse, in nats and physical qubits. -/
theorem quantum_tracial_density_reset_bound {N K : Type*}
    [Fintype N] [DecidableEq N] [Nonempty N] [Fintype K]
    (F : K → Matrix N N ℂ) (hTP : (∑ a, (F a)ᴴ*F a)=1)
    (hU : (∑ a, F a*(F a)ᴴ)=1)
    (X : Matrix N N ℂ) (hX : X.IsHermitian) (hX2 : X*X=1) (hX0 : X.trace=0)
    (m : ℕ)
    (hStateReset : ∀ A : Matrix N N ℂ, A.PosSemidef → A.trace.re=1 →
      iterateK F m A=(rateCut (N:=N):ℂ) • (1:Matrix N N ℂ)) :
    ∃ θ∈Ioo (0:ℝ) 1, H θ=0 ∧
      let B := iterateK (rev F) (m-1) X
      let v := rateCut (N:=N)*(B*B).trace.re
      let C := envelopeCandidate (θ^4) (secantL θ) L
      (m:ℝ)*C v≤2*Real.log (Fintype.card N:ℝ) ∧
      (m:ℝ)*(C v/(2*Real.log 2))≤Real.log (Fintype.card N:ℝ)/Real.log 2 := by
  sorry
end PhysicalRate
end ForgettingQuantum
