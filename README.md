# Sine Rigidity in Lean

[![CI](https://github.com/gengyunmaster/sine-rigidity-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/gengyunmaster/sine-rigidity-lean/actions/workflows/ci.yml)

This repository contains a complete Lean 4 formalization of a rigidity theorem for bandlimited functions. The mathematical target is recorded in `theorem.md`, and a detailed human-readable proof is available in `PROOF.md`.

Under the Fourier convention used in the target statement, a real-valued bounded measurable function \(f\) satisfies
\[
\|f\|_\infty \leq 1, \qquad \operatorname{supp}\widehat f \subseteq [-1,1], \qquad f'(0)=1.
\]
The checked theorem proves that the continuous representative is \(f(x)=\sin x\), with the corresponding almost-everywhere statement for an arbitrary measurable representative.

## Result

The main theorems are defined in `proof/Proof/SineRigidity.lean`:

- `Sine.sine_rigidity`: for an almost-everywhere strongly measurable real function bounded by one in \(L^\infty\), the unit-frequency bandlimit and \(f'(0)=1\) imply \(f(x)=\sin x\) almost everywhere;
- `Sine.sine_rigidity_of_continuous`: under the same hypotheses and continuity, the equality holds at every real point.

The proof first reconstructs an entire representative using a smooth frequency cutoff and verifies its optimal exponential envelope. It then applies finite Riesz interpolation at cosine zeros, analyzes the equality case, and uses Liouville's theorem to identify the representative with complex sine. See [the proof report](PROOF.md) for the mathematical argument and a guide to the Lean modules.

The full build and axiom audit pass. The main theorems depend only on Lean's standard logical axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Build

Install `elan`, then run:

```bash
cd proof
lake exe cache get
lake build
lake env lean Audit.lean
```

The Lean toolchain and all Lake dependencies are pinned in `proof/lean-toolchain` and `proof/lake-manifest.json`.

## Repository layout

- `theorem.md`: the reference mathematical statement.
- `PROOF.md`: the human-readable proof and guide to the formal modules.
- `proof/`: the Lean 4 project, including `Audit.lean`.
- `.github/workflows/ci.yml`: build and axiom-audit automation.

## License and provenance

Project source and documentation are available under the MIT License; see `LICENSE`. Mathematical references and implementation provenance are documented in `NOTICE`.

External Lake dependencies are fetched from their upstream repositories and are not vendored here. Their revisions are pinned in `proof/lake-manifest.json`; their licenses and attribution are summarized in `NOTICE`.
