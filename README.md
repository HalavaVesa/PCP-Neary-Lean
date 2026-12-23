# Lean Formalization of PCP(4) Undecidability via Binary Tag Systems

**Vesa Halava, Turlough Neary and Ville Salo**
Version 1.0.0 · [Zenodo DOI 10.5281/zenodo.25558331](https://doi.org/10.5281/zenodo.25558331)

This is the Lean 4 companion to *From Five Pairs to Four in the Post Correspondence Problem*.

**Theorem. PCP(4) is undecidable.** The reduction produces exactly four distinct ordered pairs of nonempty binary words. A solution is a nonempty sequence of indices, with repetitions allowed, for which the two concatenations agree.

## Verify the proof

Install [elan](https://github.com/leanprover/elan), Git and Bash. Allow network access for the pinned Lean 4.35.0 toolchain, Mathlib and its cache. From the extracted archive or repository root run

```bash
bash check.sh
```

The script builds in a temporary directory. If disk space is limited, set TMPDIR to a directory with room for Mathlib. A successful run ends with `Lean compilation and dependency checks passed.` Running Lake only in the core subdirectory omits the final theorem.

## Read the formalization

1. [Track construction](lean/NearyPCP4/NearyPCP4/Table1.lean) encodes the cyclic program in one binary production.
2. [Residual traversal](lean/NearyPCP4/NearyPCP4/ResidualTraversal.lean) and [cleanup](lean/NearyPCP4/NearyPCP4/HaltingCleanup.lean) describe what happens after the halt signal.
3. [Boundary invariant](lean/NearyPCP4/NearyPCP4/BoundaryInvariant.lean) controls the last letter of each deleted block. [Completeness](lean/NearyPCP4/NearyPCP4/TileCompleteness.lean) and [soundness](lean/NearyPCP4/NearyPCP4/TileSoundness.lean) connect the simulation to the four pairs.
4. [IndependentEndpointAudit.lean](lean/NearyPCP4/IndependentEndpointAudit.lean) proves `NearyPCP4.IndependentEndpointAudit.distinct_nonempty_not_computable`.

[AuditDependencies.lean](lean/NearyPCP4/AuditDependencies.lean) checks that the proof does not invoke the listed five-pair PCP conclusions. The build prints the axioms of the main result. The expected set is `propext`, `Classical.choice` and `Quot.sound`.

For an optional offline audit with the additional lean-check executable and prebuilt packages matching the pinned manifest, run

```bash
LEAN_PACKAGES=/absolute/path/to/.lake/packages bash experiments/verify-independent-endpoint.sh
```

## Citation and source credit

Halava, V., Neary, T., & Salo, V. *Lean Formalization of PCP(4) Undecidability via Binary Tag Systems* (version 1.0.0). Zenodo. https://doi.org/10.5281/zenodo.25558331

The [PCP5 source snapshot](references/PCP5/lean) supplies the cyclic simulation and computability results. All 127 files are byte-for-byte copies selected from Vesa Halava, [*Lean Formalization of PCP(5) Undecidability*](https://doi.org/10.5281/zenodo.24778217), version 1.0.0, Zenodo (2026), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The four-pair construction and its interfaces to that development are in [lean/NearyPCP4](lean/NearyPCP4).

## Licensing

The new code, scripts and documentation are licensed under [Apache 2.0](LICENSE).
The files under `references/PCP5/lean/` retain [CC BY 4.0](LICENSES/CC-BY-4.0.txt).
See [NOTICE](NOTICE) for attribution and the scope of each licence.
