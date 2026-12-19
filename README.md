# Four-pair binary PCP in Lean 4

Private research copy of the corrected construction based on Turlogh Neary’s four tiles. The source snapshot is 0455c133868968f88dbda061f0cdb4a47c40aa16.

The main theorem is `NearyPCP4.IndependentEndpointAudit.distinct_nonempty_not_computable` in [IndependentEndpointAudit.lean](lean/NearyPCP4/IndependentEndpointAudit.lean). It covers exactly four distinct ordered pairs of nonempty binary words. Matches are nonempty sequences of indices and may repeat indices.

## Building the proof

Install elan, Git and Bash. From this folder, run `bash check.sh`. This portable helper builds in a temporary directory, downloads pinned dependencies and Mathlib caches, compiles the source bridges and prints axiom and dependency checks. It requires internet access and sufficient disk space for Mathlib. The toolchain is Lean 4.35.0.

A default Lake build in the core project alone does not check the final theorem. The files under [references/PCP5/lean](references/PCP5/lean) supply the source simulation and computability results.

## Reproducing the original audit

The original [audit script](experiments/verify-independent-endpoint.sh) additionally uses the separate lean-check executable and prebuilt Mathlib packages. With those available, run

```bash
LEAN_PACKAGES=/absolute/path/to/.lake/packages bash experiments/verify-independent-endpoint.sh
```

The packages directory must match the pinned PCP5 manifest. See [AuditDependencies.lean](lean/NearyPCP4/AuditDependencies.lean) for the declarations checked for unwanted dependencies.
