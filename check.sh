#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -R "$root/lean/NearyPCP4" "$work/core"
cp -R "$root/references/PCP5/lean" "$work/ref"
cd "$work/core"
lake build NearyPCP4 NearyPCP4.Table1 NearyPCP4.TileDecoding NearyPCP4.TileSoundness NearyPCP4.TileInduction NearyPCP4.ParityIntegration
cd "$work/ref"
lake exe cache get
lake build Pcp5Lean.PCP5Unconditional Pcp5Lean.PCP5FixedSourceComputable
cp -R "$work/core/.lake/build/lib/lean/NearyPCP4"* .lake/build/lib/lean/
for name in Alpha0Bridge ResidualBridge ParityBridge TileForwardBridge EffectiveParameters EffectiveComputability IndependentEndpointAudit AuditDependencies; do
  cp "$work/core/$name.lean" .
  lake env lean "$name.lean" -o ".lake/build/lib/lean/$name.olean"
done
echo 'Lean compilation and dependency checks passed.'
