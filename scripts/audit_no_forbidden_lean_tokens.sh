#!/usr/bin/env bash
set -euo pipefail

roots=("$@")
if (( ${#roots[@]} == 0 )); then
  roots=(".")
fi

if rg -n -U --glob '*.lean' '\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|csimp|lcProof|sorryAx|ofReduceBool|ofReduceNat|trustCompiler|addDecl|addAndCompile|unsafeCast|lcCast|run_meta|run_cmd)\b|debug\.skipKernelTC|by\s+aesop\?' "${roots[@]}"; then
  echo "Forbidden Lean placeholder or trust-expanding token found." >&2
  exit 1
fi

echo "No forbidden Lean tokens found under: ${roots[*]}"
