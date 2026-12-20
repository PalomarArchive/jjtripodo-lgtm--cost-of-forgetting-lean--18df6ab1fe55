# The Cost of Forgetting

John Tripodo

> Lean verifies only the two finite-horizon converses, for classical stationary entropy and tracial quantum log dimension; the matching constructions are proved in writing, not formalized here.

> No nontracial rate or measured-only reset equivalence is asserted.

## Two headline statements

The Lean blocks below reproduce the declaration headers in context. The proof files also contain the model definitions and supporting lemmas; only these two names are submitted for comparison.

### Classical finite converse

`ForgettingClassicalConcreteConverse.classical_full_reset_bound`

```lean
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
      (m:ℝ)*bits C v≤stationaryEntropy π/Real.log 2
```

For a finite stationary Markov chain with exact full reset at time $m$ and a balanced sign of squared penultimate retention $v$, its stationary entropy in nats is at least $m C(v)$. Here $C$ is the greatest convex minorant of $v\mapsto f(v^{1/4})$ on $[0,1]$, where $f(s)=((1+s)\ln(1+s)+(1-s)\ln(1-s))/2$ with the continuous endpoint convention. Dividing by $\ln 2$ converts this to bits.

### Tracial quantum finite converse

`ForgettingQuantum.PhysicalRate.quantum_tracial_density_reset_bound`

```lean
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
      (m:ℝ)*(C v/(2*Real.log 2))≤Real.log (Fintype.card N:ℝ)/Real.log 2
```

For a finite-dimensional trace-preserving and unital Kraus channel, a balanced Hermitian involution, and exact reset of every density matrix to $I/d$ at step $m$, the same cost satisfies $m C(v)\le 2\ln d$. Equivalently the device uses at least $m C(v)/(2\ln 2)$ physical qubits. The squared retention is $\operatorname{Re}\operatorname{tr}(B^2)/d$, where $B$ is the adjoint-evolved sign at step $m-1$.

## Reproduce

Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are pinned by the toolchain and manifest. From the package root:

```sh
lake --wfail build
```

`Verify.lean` is the default build target. The clean package build completed in 6,743 jobs in 494 seconds in the clean checkout, including one resource-guard restart, with final exit 0. See [BUILD_RECEIPT.json](BUILD_RECEIPT.json) and [CHECKSUMS.txt](CHECKSUMS.txt).

```text
'ForgettingClassicalConcreteConverse.classical_full_reset_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ForgettingQuantum.PhysicalRate.quantum_tracial_density_reset_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The Palomar input is separate: `Challenge.lean` has only Mathlib imports and two intentional theorem holes; it is not imported by `Verify.lean` or `Solution.lean`. The proof dependency graph contains no holes or unlimited heartbeat settings. `Solution.lean` imports the actual proofs. To run the Comparator in a supported sandbox:

```sh
lake comparator --config comparator.json
```

See [HYPOTHESIS_LEDGER.md](HYPOTHESIS_LEDGER.md) for the complete model assumptions. [Apache-2.0](LICENSE); see [NOTICE](NOTICE) for incorporated proof sources.
