#!/usr/bin/env bash
# FORK-LAYOUT COPY for niche paper #1 — see ../PLACEMENT.md for the itemized
# differences from the ci-package original (niche-paper-1/build-amended.sh in
# ci-package/). This copy lives at niche-paper-1/build-amended.sh in the
# Rob-Phoenix fork of yang-mills-group/YM.
#
# Compile Ohta's OpenAIFiniteMass files and the niche-paper-1 statement layer
# (AmendedSpec.lean + the AuditAmended axiom audit) against the working
# group's accepted submission, inside the fork.
#
# This extends Ohta's own compile pattern (his `build.sh`, which is
# zsh-specific) in bash: his five files are compiled with direct `lean`
# invocations against the submission's Lake environment, in his order, then
# our file is compiled the same way and the audit is run.
#
# AUTHORIZATION: building these codebases was authorized by Rob (CEO) on
# Dec 25, 2026, 21:50 CST ("Go ahead: build the Yang–Mills and Ohta codebases
# for paper #1, including on GitHub."), resolving blocker B1 of
# milestone-1-log.md. This authorization covers paper #1's build work only.
#
# Prerequisites (once), in the submission directory:
#     lake exe cache get        (best effort; see milestone-2-log.md, B3)
#     lake build WilsonConstruction
# (The GitHub Actions workflow .github/workflows/verify-ym-amended.yml runs
# the whole pipeline; this script is its final phase and can also be run by
# hand inside a checkout of the fork.)
#
# Layout defaults (fork of yang-mills-group/YM; the submission project is at
# submissions/openai-20261028/submission under the repo root — the layout of
# the upstream repo at the pinned commit 319ecd5274241200b27bb5b143a59133fd670ea6):
#   SUB_DIR   defaults to <fork root>/submissions/openai-20261028/submission
#   OHTA_DIR  defaults to <fork root>/ohta/OpenAIFiniteMass
# Overrides: set SUB_DIR and/or OHTA_DIR explicitly, or set YM_REPO to a full
# clone of the upstream repo (then SUB_DIR defaults into that clone, the
# original milestone-1/2 behaviour).
set -euo pipefail
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
FORK_ROOT=$(cd "$HERE/.." && pwd)

if [ -z "${OHTA_DIR:-}" ]; then
  if [ -d "$FORK_ROOT/ohta/OpenAIFiniteMass" ]; then
    OHTA_DIR="$FORK_ROOT/ohta/OpenAIFiniteMass"
  else
    echo "error: OHTA_DIR is not set and the fork default $FORK_ROOT/ohta/OpenAIFiniteMass does not exist" >&2
    exit 1
  fi
fi

if [ -z "${SUB_DIR:-}" ]; then
  if [ -n "${YM_REPO:-}" ]; then
    SUB_DIR="$YM_REPO/submissions/openai-20261028/submission"
  elif [ -d "$FORK_ROOT/submissions/openai-20261028/submission" ]; then
    SUB_DIR="$FORK_ROOT/submissions/openai-20261028/submission"
  else
    echo "error: SUB_DIR is not set and the fork default $FORK_ROOT/submissions/openai-20261028/submission does not exist" >&2
    exit 1
  fi
fi

SUB="$SUB_DIR"
OUT="$HERE/build"
mkdir -p "$OUT" "$OHTA_DIR/build"
LP=$(cd "$SUB" && lake env printenv LEAN_PATH)
LEANBIN=$(cd "$SUB" && lake env which lean)
export LEAN_PATH="$LP:$OHTA_DIR/build:$OUT"

echo "== Ohta OpenAIFiniteMass files (his build.sh order)"
cd "$OHTA_DIR"
for f in SlotGeneric MassGap FiniteMass TraceLinear OpenAISlot; do
  echo "== Ohta: $f"
  "$LEANBIN" -o "build/$f.olean" -i "build/$f.ilean" "$f.lean"
done

echo "== AmendedSpec"
cd "$HERE"
"$LEANBIN" -o "$OUT/AmendedSpec.olean" -i "$OUT/AmendedSpec.ilean" AmendedSpec.lean
echo "== axiom audit"
"$LEANBIN" AuditAmended.lean
echo "== leanchecker --fresh =="
LEANCHECKERBIN="$(dirname "$LEANBIN")/leanchecker"
time "$LEANCHECKERBIN" -v --fresh "$OUT/AmendedSpec.olean"
