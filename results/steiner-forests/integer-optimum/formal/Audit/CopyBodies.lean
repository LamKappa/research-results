import Candidate
import Lean

/- A diagnostic, not a hypothesis of the solver. Typecheck the *actual body*
   of every copy of a duplicate constant, not only a lookup by its name. -/
open Lean
namespace C21CopyBodies
def own (n : Name) :=
  let m := n.toString
  m == "Candidate" || m == "Research" || m.startsWith "RP." || m.startsWith "Research."

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut present : NameSet := {}
  let mut repeatNames : NameSet := {}
  for h : i in [:mods.size] do
    if !own mods[i] then continue
    for ci in env.header.moduleData[i]!.constants do
      if present.contains ci.name then repeatNames := repeatNames.insert ci.name
      present := present.insert ci.name
  let mut total := 0
  let mut selected := 0
  for h : i in [:mods.size] do
    let m := mods[i]
    if !own m then continue
    for ci in env.header.moduleData[i]!.constants do
      let n := ci.name
      if !repeatNames.contains n then continue
      let some cur := env.find? n | throwError "Missing active constant {n}"
      let some idx := env.getModuleIdxFor? n | throwError "Missing owner {n}"
      let some t := ci.value? true | throwError "No proof body {n}"
      let some u := cur.value? true | throwError "No active body {n}"
      unless ci.isTheorem && cur.isTheorem && !ci.isUnsafe && !ci.isPartial do
        throwError "Unexpected kind {m} {n}"
      unless ci.levelParams == cur.levelParams do throwError "Different levels {m} {n}"
      let .ok inferred := Kernel.check env {} t | throwError "Bad proof body {m} {n}"
      unless Kernel.isDefEqGuarded env {} inferred ci.type do
        throwError "Own type mismatch {m} {n}"
      unless Kernel.isDefEqGuarded env {} ci.type cur.type do
        throwError "Active type mismatch {m} {n}"
      -- A module index locates the name. The active proof value is checked independently.
      let active := idx.toNat == i
      if active then
        let .ok currentType := Kernel.check env {} u | throwError "Invalid active proof {n}"
        unless Kernel.isDefEqGuarded env {} currentType cur.type do
          throwError "Invalid active type {n}"
        selected := selected + 1
      let raw := Json.mkObj [
        ("module",toJson m.toString),("name",toJson n.toString),
        ("moduleIndex",toJson (mods[idx.toNat]!).toString),("indexed",toJson active),
        ("sameType",toJson (ci.type == cur.type)),("sameValue",toJson (t == u)),
        ("uses",toJson (ci.getUsedConstantsAsSet.toArray.map Name.toString))]
      IO.println ("CHECKED " ++ raw.compress)
      total := total+1
  unless total == 369 && selected == 176 do throwError "Unexpected counts"
  IO.println s!"DONE {total} {selected}"

end C21CopyBodies
