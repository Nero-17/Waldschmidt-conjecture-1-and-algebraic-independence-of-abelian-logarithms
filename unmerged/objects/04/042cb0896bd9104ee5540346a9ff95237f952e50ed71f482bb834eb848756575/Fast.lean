/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Sebastian Ullrich
-/
import Lean.CoreM
import Lean.Replay
import Lake.Load.Manifest
import LeanExport.Parse

open Lean

def println (msg : String) (silent : Bool) : IO Unit :=
  unless silent do
    IO.println msg

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath "/mnt/q248/lean-4.36.0-linux"
  let imports := #[{module := `Mathlib : Import}]
  let (_, s) ← importModulesCore imports |>.run
  let env ← finalizeImport s imports {} 0 false false (isModule := true)
  let mut ker := env.toKernelEnv
  for arg in args do
    for line in (← IO.FS.lines arg) do
      let module := line.toName
      let mFile ← findOLean module
      let mut fnames := #[mFile]
      let sFile := OLeanLevel.server.adjustFileName mFile
      if (← sFile.pathExists) then
        fnames := fnames.push sFile
        let pFile := OLeanLevel.private.adjustFileName mFile
        if (← pFile.pathExists) then
          fnames := fnames.push pFile
      let parts ← readModuleDataParts fnames
      if h : parts.size = 0 then throw <| IO.userError "empty" else
      let mut newConstants := {}
      for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
        newConstants := newConstants.insert name ci
      ker ← ker.replay newConstants
      IO.println s!"replayed {module}"
      (← IO.getStdout).flush
  return 0
