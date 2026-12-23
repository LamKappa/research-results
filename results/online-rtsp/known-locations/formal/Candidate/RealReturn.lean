import Candidate.PaidChoice
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {l fixed need marks later line : List V} {F G : Branch.Family V} {E : Rat}

variable {vs : List V} {pending : V → Bool} {B q : Rat}

variable {left : V → List V} {done : List V} {id0 : Nat}


def reconnect (d : Space V) (X : List V) (o : V) (line : List V) (J : Nat) :=
  let shortcut := recordFirst (X.erase o) line
  let fresh := Route.nearOrder d X o (method J)
  if via d o o shortcut ≤ via d o o fresh then shortcut else fresh

theorem restricted (h : Near d pool o line) (sub : X ⊆ pool) (nd : X.Nodup) (root : o ∈ X) :
    (o::recordFirst (X.erase o) line).Perm X ∧
    via d o o (recordFirst (X.erase o) line) ≤ via d o o line := by
  have v : X.erase o ⊆ line := by
    intro i m
    exact (List.mem_cons.mp (h.1.symm.subset (sub (List.mem_of_mem_erase m)))).resolve_left
      (nd.mem_erase_iff.mp m).1
  obtain ⟨k,n,e⟩ := first_record (nd.erase o) line
  have f := (List.perm_ext_iff_of_nodup n (nd.erase o)).mpr
    (fun i => ⟨fun t => ((e i).mp t).1,fun t => (e i).mpr ⟨t,v t⟩⟩)
  exact ⟨(f.cons _).trans (List.perm_cons_erase root).symm,via_subsequence _ _ _ k⟩

theorem Geometry.relink {J : Nat} (h : Geometry d pool o se s t (2*sparseFactor J))
    (near : Near d (backbone d pool se t o) o line)
    (sub : X ⊆ backbone d pool se t o) (nd : X.Nodup) (root : o ∈ X) :
    let cut := reconnect d X o line J
    Near d X o cut ∧ 0 ≤ via d o o cut ∧ via d o o cut ≤ via d o o line := by
  have a := h.near_subset sub nd root
  obtain ⟨k,v⟩ := restricted near sub nd root
  dsimp only [reconnect];split
  · rename_i le
    exact ⟨⟨k,fun _ p => Rat.le_trans le (a.2 _ p)⟩,Route.via_pos ..,v⟩
  · rename_i p
    have swap (u w : Rat) : ¬u ≤ w → w ≤ u := by grind
    exact ⟨a,Route.via_pos ..,Rat.le_trans (swap _ _ p) v⟩

end OnlineRTSP.Geo
