# Lean Package

This directory contains the pinned Lean 4 and Mathlib project.

Useful commands:

```bash
lake exe cache get
lake build
lake env lean Audit.lean
```

The library root is `Proof.lean`. Project sources are in `Proof/`, and `Audit.lean` prints the axiom dependencies of the main checked results.
