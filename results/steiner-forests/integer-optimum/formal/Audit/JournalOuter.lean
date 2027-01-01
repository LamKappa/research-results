import Candidate
import RP.SF165LP.Termination
import Lean

/- Graph inspection only. Traverse imports without using the cached answer
   to any axiom query, starting from every project constant and every copy. -/
open Lean
namespace C21Outer
def localModule (n : Name) :=
  let m := n.toString
  m == "Candidate" || m == "Research" || m.startsWith "RP." || m.startsWith "Research."

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let mods := env.header.moduleNames
  let some dest ← IO.getEnv "C21_FRONTIER" | throwError "missing frontier path"
  let file ← IO.FS.Handle.mk dest .writeNew
  let mut visited : NameSet := {}
  let mut todo : List Name := []
  let mut count := 0
  for h : i in [:mods.size] do
    if !localModule mods[i] then continue
    for ci in env.header.moduleData[i]!.constants do
      visited := visited.insert ci.name
  for h : i in [:mods.size] do
    if !localModule mods[i] then continue
    for ci in env.header.moduleData[i]!.constants do
      let used := ci.getUsedConstantsAsSet.toArray
      for n in used do
        if visited.contains n then continue
        visited := visited.insert n
        todo := n :: todo
  file.putStrLn s!"START {todo.length}"
  file.flush
  while !todo.isEmpty do
    let some n := todo.head? | throwError "empty list"
    todo := todo.tail
    let some ci := env.find? n | throwError "no external type for {n}"
    let deps := ci.getUsedConstantsAsSet.toArray
    let tag := match ci with
      | .axiomInfo .. => "axiom"
      | .inductInfo .. => "inductive"
      | .ctorInfo .. => "constructor"
      | .recInfo .. => "recursor"
      | .quotInfo .. => "quotient"
      | .defnInfo .. => "definition"
      | .thmInfo .. => "theorem"
      | .opaqueInfo .. => "opaque"
    let j := toJson (n.toString, tag, ci.isUnsafe, ci.isPartial, deps.map Name.toString)
    file.putStrLn ("ITEM " ++ j.compress)
    count := count+1
    for q in deps do
      if visited.contains q then continue
      visited := visited.insert q
      todo := q::todo
  file.putStrLn s!"END {count}"
  file.flush
  IO.println s!"{count} external nodes inspected"
end C21Outer
