module

public import ForgettingQuantumOppositeOperatorChargeProof
public import ForgettingQuantumFirstQuantumAverageProof
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.FieldSimp

@[expose] public section

open Matrix Set
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace TwoChargeAssemblyProof
open KrausFrenkelProof PlatypusTraceExpVariational OppositeOperatorChargeProof
open OppositeCurvatureProof OppositeEndpointProof

theorem opposite_quantum_average_charge {N K I : Type*}
    [Fintype N] [DecidableEq N] [Fintype K] [Fintype I]
    (F : K → Matrix N N ℂ) (hTP : (∑ a, (F a)ᴴ*F a)=1)
    (hU : forward F (1:Matrix N N ℂ)=1)
    (X : Matrix N N ℂ) (hX : X.IsHermitian) (hX2 : X*X=1)
    (ρ : I → Matrix N N ℂ) (hρ : ∀ i, (ρ i).PosSemidef) (hρ1 : ∀ i, (ρ i).trace.re=1)
    (α x : I → ℝ) (hα : ∀ i, 0 ≤ α i) (hα1 : (∑ i, α i)=1)
    (hCancel : ∀ Γ : Matrix N N ℂ, (∑ i, α i*x i*(forward F (ρ i)*Γ).trace.re)=0)
    {s D W : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hD : 0 ≤ D)
    (hDval : D=slopeLog s*s/2-2*binaryShape s)
    (hSignal : (∑ i, α i*x i*(ρ i*X).trace.re)=W) :
    slopeLog s*W-D-2*binaryShape s*(∑ i, α i*|x i|)-
      (binaryShape s+D)*(∑ i, α i*(x i)^2) ≤
      ∑ i, α i*(matEntropy (forward_psd F (hρ i)).isHermitian - matEntropy (hρ i).isHermitian) := by
  obtain ⟨Γ,hΓ⟩ := opposite_Kraus_operator_charge F hTP hU X hX hX2 hs hD hDval
  let L : I → ℝ := fun i =>
    slopeLog s*(α i*x i*(ρ i*X).trace.re)-α i*D-
      (2*binaryShape s)*(α i*|x i|)-
      (binaryShape s+D)*(α i*(x i)^2)-α i*x i*(forward F (ρ i)*Γ).trace.re
  have hi (i : I) : L i ≤
      α i*(matEntropy (forward_psd F (hρ i)).isHermitian-matEntropy (hρ i).isHermitian) := by
    have hh := mul_le_mul_of_nonneg_left (hΓ (ρ i) (hρ i) (hρ1 i) (x i)) (hα i)
    dsimp [L]
    nlinarith only [hh]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  simp only [L,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
    hα1,one_mul,hSignal,hCancel Γ,sub_zero] at hh
  exact hh

theorem first_charge_coefficient_alignment {I : Type*} [Fintype I] (α t : I → ℝ)
    (s J h L v : ℝ) (hs : 0 < s) :
    (∑ i, α i*(2*|t i|/s))*(J/s^2)-(v/s^2)*(h/(2*s))+
      (∑ i, α i*((t i)^2/s^2))*(L/s^4) =
      2*J*(∑ i, α i*|t i/s^3|) - (h*v/(2*s^3)) +
      L*(∑ i, α i*(t i/s^3)^2) := by
  have hc₁ (i : I) : α i*(2*|t i|/s)*(J/s^2) =
      (2*J)*(α i*|t i/s^3|) := by
    rw [abs_div,abs_of_pos (pow_pos hs 3)]
    field_simp [hs.ne']
  have hc₂ (i : I) : α i*((t i)^2/s^2)*(L/s^4) =
      L*(α i*(t i/s^3)^2) := by
    field_simp [hs.ne']
  rw [Finset.sum_mul,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum]
  simp only [hc₁,hc₂]
  have hmid : v/s^2*(h/(2*s)) = h*v/(2*s^3) := by
    field_simp [hs.ne']
  rw [hmid]

theorem complementary_charge_add {T₁ T₂ H V D A B : ℝ}
    (hFirst : A-H*V/2+B ≤ T₁)
    (hOpposite : H*V-D-A-B ≤ T₂) : H*V/2-D ≤ T₁+T₂ := by
  linarith only [hFirst,hOpposite]

#print axioms opposite_quantum_average_charge
#print axioms first_charge_coefficient_alignment
#print axioms complementary_charge_add

end TwoChargeAssemblyProof
end ForgettingQuantum
