# Hypothesis ledger

Author: John Tripodo

**LEAN_VERIFIED (finite converses).** This ledger records genuine model inputs, not additional proof assumptions. See the two declarations in `Verify.lean`. Logarithms are natural unless explicitly marked in bits or qubits.

| Endpoint | Model input or defined quantity | Meaning |
| --- | --- | --- |
| Classical | `S`, `Fintype S`, `DecidableEq S`, `MeasurableSpace S`, `MeasurableSingletonClass S` | Finite state space with decidable equality, a measurable structure and measurable singleton sets. |
| Classical | `π`, `hπ₀`, `hπ` | Nonnegative stationary masses summing to one; no full-support hypothesis. |
| Classical | `P`, `hP₀`, `hP`, `hsP` | Nonnegative, row-stochastic transition matrix preserving `π`. No reversibility or irreducibility hypothesis. |
| Classical | `m`, `hreset` | Natural horizon and exact full reset: `P^m = reset π`; every row is `π`. |
| Classical | `readout`, `hbal` | Boolean readout whose `signCode` has stationary mean zero. |
| Classical | `v`, `stationaryEntropy π` | Defined retention `Σ_a π(a) ((P^(m−1)y)(a))²`, where `y = signCode ∘ readout`; Shannon entropy of `π`, not log-cardinality. The standard conversion `H(π) ≤ ln |S|` is separate. |
| Quantum | `N`, `Fintype N`, `DecidableEq N`, `Nonempty N`, `K`, `Fintype K` | Nonempty finite dimension indexed by `N` and finite Kraus index `K`; `d = |N|`. |
| Quantum | `F`, `hTP`, `hU` | The fixed step is `A ↦ Σ_a F_a A F_a†`. Both `Σ_a F_a† F_a = I` (trace preservation) and `Σ_a F_a F_a† = I` (unitality) are explicit. |
| Quantum | `X`, `hX`, `hX2`, `hX0` | Hermitian sign, `X² = I`, with zero trace. |
| Quantum | `m`, `hStateReset` | At step `m`, every PSD matrix of real trace one maps to `I/d`; not just a readout or a chosen ensemble. |
| Quantum | `B`, `v` | `B = iterateK (rev F) (m−1) X` under the adjoint Kraus map; `v = Re tr(B²)/d`. The physical memory unit is `log₂ d`, which need not be an integer. |
| Both | `θ`, `C` | The conclusions produce a root `0 < θ < 1` with `H θ = 0`. `L(v) = f(v^(1/4))`; `C = envelopeCandidate (θ^4) (secantL θ) L` is the proved explicit lower convex envelope, not a model input. `m−1` is natural subtraction; the operational per-step interpretation uses `m ≥ 1`. |

**Proved, not assumed in the two statements:** the scalar envelope properties, the conversion from reset on all densities to the adjoint identity, both information-charge arguments, the telescopes, and the unit conversion. Unitality and trace preservation are separate assumptions. No additional proof axioms are allowed beyond `propext`, `Classical.choice`, and `Quot.sound`.

**WRITTEN_PROOF:** the asymptotic matching constructions, including all timing memory. **OUT OF SCOPE:** nontracial models and any equivalence with erasing only a selected readout.
