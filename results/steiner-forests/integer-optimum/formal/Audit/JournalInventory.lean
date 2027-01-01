import Candidate
import RP.SF165LP.Termination
import Lean

open Lean

namespace ScopeRead
def part (m : Name) : Bool :=
  let s := m.toString
  s == "Candidate" || s == "Research" || s.startsWith "RP." || s.startsWith "Research."

def key (ci : ConstantInfo) : String := match ci with
  | .defnInfo .. => "def"
  | .thmInfo .. => "theorem"
  | .opaqueInfo .. => "opaque"
  | .axiomInfo .. => "axiom"
  | .inductInfo .. => "induct"
  | .ctorInfo .. => "ctor"
  | .recInfo .. => "rec"
  | .quotInfo .. => "quot"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let some path ← IO.getEnv "C21_AUDIT" | throwError "missing output destination"
  let file ← IO.FS.Handle.mk path .writeNew
  let mut seen := 0
  let mut users := 0
  for h : i in [:mods.size] do
    let m := mods[i]
    if !part m then continue
    let md := env.header.moduleData[i]!
    file.putStrLn s!"MODULE\t{m}"
    file.flush
    for ci in md.constants do
      let n := ci.name
      let some selected := env.getModuleIdxFor? n | throwError "missing module {n}"
      if selected.toNat != i then
        file.putStrLn s!"ALIAS\t{n}\t{m}\t{mods[selected.toNat]!}"
        continue
      let span ← findDeclarationRanges? n
      let (lo,hi) := match span with
        | none => (0,0)
        | some r => (r.selectionRange.pos.line,r.range.endPos.line)
      let flags := [n.isInternal, isPrivateName n,ci.isUnsafe,ci.isPartial,ci.hasValue true]
      let used := ci.getUsedConstantsAsSet.toList.map Name.toString
      let item := (toJson (m.toString,n.toString,key ci,lo,hi,flags,used)).compress
      file.putStrLn s!"ITEM\t{item}"
      seen := seen+1
      if !n.isInternal && !isPrivateName n && lo > 0 then users := users+1
  file.putStrLn s!"DONE\t{seen}\t{users}"
  file.flush
  IO.println s!"Read {seen} project constants, {users} with public names and locations"
end ScopeRead
