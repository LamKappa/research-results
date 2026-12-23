import Front

namespace UnknownLocations.Cost
open OnlineRTSP.Network

-- Avoid running the general ellipsoid evaluator on the two smallest
-- dimensions. Both fast branches are equal to the full implementation.
def smallRoute (m : Static.Table) : Nat → List Nat
  | 0 => []
  | 1 => if Static.Valid (Static.get m 2) then [1] else []
  | n+2 => Static.route m (n+2)

theorem small_same (m : Static.Table) (n : Nat) : smallRoute m n = Static.route m n := by
  cases n with
  | zero =>
    rw [smallRoute,Static.route]
    dsimp only
    split
    · next h =>
      have p := (static_route (Static.asSpace _ h) (pool:=List.finRange 1)
        (vs:=List.finRange 1) (r:=0) (List.mem_finRange _) (List.nodup_finRange _)
        List.mem_finRange (List.nodup_finRange _)).1
      rw [List.finRange_succ,List.erase_cons_head] at p
      have e : (List.finRange 0).map Fin.succ = [] := rfl
      rw [e] at p
      rw [List.finRange_succ,e,p.eq_nil];rfl
    · rfl
  | succ n =>
    cases n with
    | succ => rfl
    | zero =>
      rw [smallRoute,Static.route]
      dsimp only
      by_cases h : Static.Valid (Static.get m 2)
      · have p := (static_route (Static.asSpace _ h) (pool:=List.finRange 2)
          (vs:=List.finRange 2) (r:=0) (List.mem_finRange _) (List.nodup_finRange _)
          List.mem_finRange (List.nodup_finRange _)).1
        have e : (List.finRange 2).erase 0 = [⟨1,by decide⟩] := by decide
        rw [e] at p
        simp only [h,↓reduceIte,↓reduceDIte,p.eq_singleton];rfl
      · simp [h]

def runFast (m : Static.Table) := smallRoute m (m.length-1)
theorem fast_eq : runFast = Static.solve := funext fun _ => small_same _ _

def test (l : List Job) :=
  (quiet (stateQ (3/2) runFast l)).map (fun p =>
    (p.1.start,p.2.1.map (fun v => (v.job.id,v.stamp)),p.2.2))

theorem test_eq (a : List Job) :
    quiet (stateQ (3/2) runFast a) = script (unknownTSP a).quiet.log := by
  rw [fast_eq,silent];rfl

#eval test []
#eval test [⟨1,0,[0]⟩,⟨2,0,[3,3]⟩]
#eval test [⟨1,0,[3]⟩,⟨2,4,[3,0]⟩,⟨3,5,[2,1,1]⟩]
#eval test [⟨1,0,[3]⟩,⟨2,10,[4,1]⟩,⟨3,10,[4,1,0]⟩]
#print axioms test_eq
end UnknownLocations.Cost
