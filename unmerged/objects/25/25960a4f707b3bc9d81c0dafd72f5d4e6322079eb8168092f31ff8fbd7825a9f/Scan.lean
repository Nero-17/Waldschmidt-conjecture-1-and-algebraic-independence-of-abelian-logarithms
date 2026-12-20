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
  let ker := env.toKernelEnv
  let mut seen : Std.HashMap Name (Name × ConstantInfo) := {}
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
      let part := parts[parts.size-1].1
      if part.constNames.size != part.constants.size then throw <| IO.userError "size mismatch"
      for imp in parts[0].1.imports do
        IO.println s!"I\t{module}\t{imp.module}"
      for name in part.constNames, ci in part.constants do
        let kind := match ci with
          | .thmInfo _ => "T"
          | .defnInfo _ => "D"
          | .ctorInfo _ => "C"
          | .inductInfo _ => "I"
          | .recInfo _ => "R"
          | .quotInfo _ => "Q"
          | .axiomInfo _ => "A"
          | .opaqueInfo _ => "O"
        let status := if ci.isUnsafe then "unsafe" else if ci.isPartial then "partial" else "safe"
        IO.println s!"C\t{module}\t{kind}\t{status}\t{name}"
        if name != ci.name then throw <| IO.userError "name mismatch"
        if !ci.isUnsafe && !ci.isPartial then
          let prev := (seen[name]?).orElse fun _ => (ker.find? name).map (fun x => (`Mathlib,x))
          if let some (m, old) := prev then
            let same := match ci, old with
              | .thmInfo a, .thmInfo b => a.name == b.name && a.type == b.type && a.levelParams == b.levelParams && a.all == b.all
              | _, _ => false
            IO.println s!"X\t{module}\t{m}\t{name}\t{same}\t{ci == old}"
          else
            seen := seen.insert name (module,ci)
      for ci in part.constants do
        if !ci.isUnsafe && !ci.isPartial then
          for n in ci.getUsedConstantsAsSet do
            if let some (m, _) := seen[n]? then
              if m != module then IO.println s!"D\t{module}\t{m}\t{n}"
            else if (ker.find? n).isNone then IO.println s!"U\t{module}\t{ci.name}\t{n}"
      IO.println s!"M\t{module}"
  return 0
