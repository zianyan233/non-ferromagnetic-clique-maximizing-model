#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake/build/lib/lean
for name in SpinRoot SpinScale SpinModel SpinConnected SpinComponents; do
  lake env lean -j1 -DwarningAsError=true -o ".lake/build/lib/lean/$name.olean" "$name.lean"
done
lake env lean -j1 -DwarningAsError=true CliqueCounterexample.lean
