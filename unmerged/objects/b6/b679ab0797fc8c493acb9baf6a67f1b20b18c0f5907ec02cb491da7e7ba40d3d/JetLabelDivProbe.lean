import Mathlib
open Lean
run_cmd do
  let env ← getEnv
  for (n, _) in env.constants.toList do
    let s := toString n
    if (s.contains "WeierstrassCurve" && (s.contains "Ψ" || s.contains "ψ" || s.contains "smul")) && !s.contains "._" then
      logInfo m!"{n}"
