#!/usr/bin/env bash
# Offline, isolated rebuild; override LEAN_PACKAGES and optionally KEEP_AUDIT_SCRATCH=1.
set -euo pipefail
repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
packages=${LEAN_PACKAGES:-/opt/lean/.lake/packages}
[[ -d "$packages/mathlib/.lake/build/lib/lean" ]] || { echo "Prebuilt Mathlib packages not found: $packages" >&2; exit 1; }
command -v lake >/dev/null; command -v lean-check >/dev/null
scratch=$(mktemp -d "${TMPDIR:-$(dirname "$repo")}/neary-endpoint-audit.XXXXXXXX")
if [[ ${KEEP_AUDIT_SCRATCH:-0} == 1 ]]; then echo "Scratch: $scratch"; else trap 'rm -rf "$scratch"' EXIT; fi
cp -a "$repo/lean/NearyPCP4" "$scratch/local"
cp -a "$repo/references/PCP5/lean" "$scratch/reference"
rm -rf "$scratch/local/.lake" "$scratch/reference/.lake"
for d in local reference; do mkdir -p "$scratch/$d/.lake"; ln -s "$packages" "$scratch/$d/.lake/packages"; done
cd "$scratch/local"
lake build NearyPCP4 NearyPCP4.Table1 NearyPCP4.TileDecoding NearyPCP4.TileSoundness NearyPCP4.TileInduction NearyPCP4.ParityIntegration
# Explicitly check every local target in the imported bridge closure.
for x in NearyPCP4.lean NearyPCP4/{Table1,TileCompleteness,TileSoundness,TileDecoding,TileInduction,PhaseAlignment,CReadParity,ResidualTraversal,ResidualSafety,BoundaryInvariant,HaltingCleanup,ParityIntegration}.lean; do
  lake env lean-check --one-shot --timeout 600 "$x"
done
cd "$scratch/reference"
lake build Pcp5Lean.PCP5Unconditional Pcp5Lean.PCP5FixedSourceComputable
cp -a "$scratch/local/.lake/build/lib/lean/NearyPCP4"* .lake/build/lib/lean/
for x in Alpha0Bridge ResidualBridge ParityBridge TileForwardBridge EffectiveParameters EffectiveComputability; do
  cp "$repo/lean/NearyPCP4/$x.lean" .
  lake env lean "$x.lean" -o ".lake/build/lib/lean/$x.olean"
  lake env lean-check --one-shot --timeout 600 "$x.lean"
done
  cp "$repo/lean/NearyPCP4/IndependentEndpointAudit.lean" .
  lake env lean IndependentEndpointAudit.lean -o .lake/build/lib/lean/IndependentEndpointAudit.olean
  lake env lean-check --one-shot --timeout 600 --expect NearyPCP4.IndependentEndpointAudit.distinct_nonempty_not_computable IndependentEndpointAudit.lean
  cp "$repo/lean/NearyPCP4/AuditDependencies.lean" .
  lake env lean AuditDependencies.lean
  lake env lean-check --one-shot --timeout 600 AuditDependencies.lean
echo 'Independent endpoint verification PASSED'
