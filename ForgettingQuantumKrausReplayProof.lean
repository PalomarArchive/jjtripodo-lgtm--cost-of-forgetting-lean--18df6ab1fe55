module

public import CostOfForgettingDefs

public import ForgettingQuantumKrausAdjoint
public import ForgettingQuantumProcessMomentProof
public import ForgettingQuantumPhysicalSpectralTestsProof
public import ForgettingQuantumSignOutputRangeProof
public import ForgettingQuantumChoiMiddleLossProof

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder BigOperators

namespace ForgettingQuantum
namespace KrausReplayProof
open KrausFrenkelProof PhysicalSpectralTestsProof SignOutputRangeProof
open PlatypusTraceExpVariational ChoiReverseProof ChoiStateProof ChoiBasisProof
open UniformChoiBlockProof ChoiMiddleLossProof ReferenceLossProof



theorem kraus_adjoint_complex {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K]
    (F : K → Matrix N N ℂ) (A B : Matrix N N ℂ) :
    (forward F A*B).trace=(A*forward (rev F) B).trace := by
  have h := sandwichSum_trace_adjoint F (rev F) A B
  simpa only [sandwichSum,LinearMap.coe_mk,AddHom.coe_mk,forward,rev,
    Matrix.conjTranspose_conjTranspose] using h

theorem iterateK_adjoints {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K]
    (F : K → Matrix N N ℂ) (j : ℕ) (A B : Matrix N N ℂ) :
    (iterateK F j A*B).trace=(A*iterateK (rev F) j B).trace :=
  replay_adjoint (forwardComplexLinear F) (forwardComplexLinear (rev F)) tracePair
    (kraus_adjoint_complex F) j A B

theorem iterateK_psd {N K : Type*} [Fintype N] [Fintype K]
    (F : K → Matrix N N ℂ) (j : ℕ) {A : Matrix N N ℂ} (hA : A.PosSemidef) :
    (iterateK F j A).PosSemidef := by
  induction j with
  | zero => exact hA
  | succ j ih => exact forward_psd F ih

theorem iterateK_hermitian {N K : Type*} [Fintype N] [Fintype K]
    (F : K → Matrix N N ℂ) (j : ℕ) {A : Matrix N N ℂ} (hA : A.IsHermitian) :
    (iterateK F j A).IsHermitian := by
  induction j with
  | zero => exact hA
  | succ j ih => exact forward_hermitian F ih

theorem iterateK_trace {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K]
    (F : K → Matrix N N ℂ) (hTP : (∑ a, (F a)ᴴ*F a)=1)
    (j : ℕ) (A : Matrix N N ℂ) : (iterateK F j A).trace=A.trace := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (forward F (iterateK F j A)).trace=A.trace
    exact (sandwichSum_trace_preserving F (rev F) hTP (iterateK F j A)).trans ih

theorem iterateK_unit {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K]
    (F : K → Matrix N N ℂ) (hU : (∑ a, F a*(F a)ᴴ)=1) (j : ℕ) :
    iterateK F j (1:Matrix N N ℂ)=1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change forward F (iterateK F j (1:Matrix N N ℂ))=1
    rw [ih]
    simpa only [forward,mul_one] using hU

theorem iterateK_choi_psd {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K]
    (F : K → Matrix N N ℂ) {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    (choi c (iterateK F j)).PosSemidef := by
  induction j with
  | zero => exact choi_id_psd hc
  | succ j ih =>
    change (choi c (forward F ∘ iterateK F j)).PosSemidef
    exact choi_forward_psd F (iterateK F j) c ih

noncomputable def entropyAt {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K]
    (F : K → Matrix N N ℂ) {c : ℝ} (hc : 0 ≤ c) (j : ℕ) : ℝ :=
  matEntropy (iterateK_choi_psd F hc j).isHermitian

noncomputable def dropAt {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K]
    (F : K → Matrix N N ℂ) {c : ℝ} (hc : 0 ≤ c) (j : ℕ) : ℝ :=
  entropyAt F hc (j+1)-entropyAt F hc j

theorem entropyAt_reverse {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K]
    (F : K → Matrix N N ℂ) {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    entropyAt F hc j = entropyAt (rev F) hc j :=
  choi_adjoint_entropy c (iterateK F j) (iterateK (rev F) j) (iterateK_adjoints F j)
    (iterateK_choi_psd F hc j).isHermitian (iterateK_choi_psd (rev F) hc j).isHermitian

theorem dropAt_reverse {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K]
    (F : K → Matrix N N ℂ) {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    dropAt F hc j = dropAt (rev F) hc j := by
  unfold dropAt
  rw [entropyAt_reverse F hc j,entropyAt_reverse F hc (j+1)]

theorem dropAt_middle {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K]
    (F : K → Matrix N N ℂ) (hTP : (∑ a, (F a)ᴴ*F a)=1)
    (U : Matrix N N ℂ) (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1) {c : ℝ} (hc : 0<c)
    (j : ℕ) :
    c*(∑ i, (matEntropy (forward_psd F (iterateK_psd F j (frameProjector_psd U i))).isHermitian -
        matEntropy (iterateK_psd F j (frameProjector_psd U i)).isHermitian)) ≤
      dropAt F hc.le j := by
  have hh := arbitrary_middle_basis_loss F hTP U hu hu' (iterateK F j)
    (fun _ => iterateK_psd F j) (iterateK_trace F hTP j) c hc (iterateK_choi_psd F hc.le j)
  have hC : forward (lift F) (choi c (iterateK F j)) = choi c (iterateK F (j+1)) :=
    choi_forward F (iterateK F j) c
  have he : matEntropy (forward_psd (lift F) (iterateK_choi_psd F hc.le j)).isHermitian =
      entropyAt F hc.le (j+1) :=
    entropy_congr _ _ hC
  rw [he] at hh
  exact hh

#print axioms kraus_adjoint_complex
#print axioms iterateK_adjoints
#print axioms iterateK_choi_psd
#print axioms entropyAt_reverse
#print axioms dropAt_middle

end KrausReplayProof
end ForgettingQuantum
