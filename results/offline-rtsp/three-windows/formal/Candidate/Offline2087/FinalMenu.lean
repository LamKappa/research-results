import Candidate.Offline2087.MatchTime
namespace Offline2087.Root
open OnlineRTSP OnlineRTSP.Network Blocks Quota Lattice

variable {n : Nat}
def catalogue (m : Nat) (I : Input n) :=
  choices (product (List.finRange (m+1)) (sites (coreN I))) (m+1)
def output (m : Nat) (I : Input n) (p : 0<upper I) :=
  let f := field m I p
  let t := Blocks.rows f (dimension m I) (m+1) (Blocks.capacity (field m I p)) (2*(m+1)) (fun _ => true)
  t.flatMap (fun h => (catalogue m I).map fun l => restore I (report I p h l))
def menu (m : Nat) : Menu := fun i =>
  if p : 0<upper i.inp then output m i.inp p else []

variable {m : Nat}
theorem enumerated (I : Input n) {l : Way m I} (g : Road m I) (t : colors l=used g) :
    l.map entry∈catalogue m I := by
  apply choices_iff.mpr
  constructor
  · intro u _
    exact pair_mem.mpr ⟨List.mem_finRange _,all_sites _⟩
  · have x := congrArg List.length t
    have k : (used g).length≤(List.finRange (m+1)).length := List.length_filter_le ..
    rw [colors,List.length_map] at x
    rw [List.length_finRange] at k
    rw [List.length_map,x];exact k

theorem represents_all (a : m+1=1000000) : represents (menu m) := by
  intro i p xs cmp
  let I := i.inp
  obtain ⟨l,h,row,j,c,f,cost⟩ := chosen a p cmp.full
  have nd : (colors l).Nodup := by rw [c];exact unique _
  have sub := (first_record (List.nodup_finRange (coreN I))
    ((l.map entry).flatMap (events I p h))).1
  obtain ⟨L,k,e,y⟩ := legs j rfl (ready a f j nd) (report I p h (l.map entry)) sub
  have w : Full (Offline2087.service L) := by rw [e];exact full_output f j nd
  rw [c] at y
  refine ⟨L,realize a y k w cost,?_⟩
  rw [e,menu,dite_eq_left p]
  exact List.mem_flatMap.mpr ⟨h,row,List.mem_map.mpr ⟨_,enumerated I _ c,rfl⟩⟩
end Offline2087.Root
