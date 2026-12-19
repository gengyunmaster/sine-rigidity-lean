# Sine Rigidity in Lean

[![CI](https://github.com/gengyunmaster/sine-rigidity-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/gengyunmaster/sine-rigidity-lean/actions/workflows/ci.yml)

This repository contains a work-in-progress Lean 4 formalization of a rigidity theorem for bandlimited functions. The mathematical target is recorded in `theorem.md`.

Under the Fourier convention used in the target statement, a real-valued bounded measurable function \(f\) satisfies
\[
\|f\|_\infty \leq 1, \qquad \operatorname{supp}\widehat f \subseteq [-1,1], \qquad f'(0)=1.
\]
The goal is to prove that its continuous representative is \(f(x)=\sin x\), with the corresponding almost-everywhere statement for an arbitrary measurable representative.

## Current status

The original theorem is not yet fully formalized. The repository currently contains checked proofs of the following components:

- finite Riesz interpolation estimates on cosine-zero sets;
- equality at every cosine zero for an extremal entire function;
- the entire-function classification \(F(z)=\sin z+c\cos z\);
- exclusion of the cosine term for real-valued extremals;
- an optimal exponential envelope obtained from approximate exponential bounds;
- the tempered-distribution and bandlimit interface.

The remaining mathematical work is the construction of the entire representative from the original Fourier-bandlimit hypothesis, followed by final assembly and the human-readable proof report.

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
- `proof/`: the Lean 4 project.
- `.github/workflows/ci.yml`: build and axiom-audit automation.

## License and provenance

Project source and documentation are available under the MIT License; see `LICENSE`. Mathematical references and implementation provenance are documented in `NOTICE`.

External Lake dependencies are fetched from their upstream repositories and are not vendored here. Their revisions are pinned in `proof/lake-manifest.json`; their licenses and attribution are summarized in `NOTICE`.
