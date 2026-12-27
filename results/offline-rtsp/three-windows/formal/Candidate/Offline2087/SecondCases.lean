import Candidate.Offline2087.SecondRegionCode
import Candidate.Offline2087.ThreeWindows
namespace Offline2087.Root
open OnlineRTSP OnlineRTSP.Network Blocks Quota Lattice

variable {m n : Nat} {I : Input n} {p : 0<upper I} {xs : Orders I}
    {i j : Color m} {e : Hop (coreN I)}
theorem chosenF (a : m+1=1000000) (p : 0<upper I) (full : Full xs) :
    ∃ l : Stops (Color m) (SiteOf I), ∃ h∈
      Blocks.secondRows (field m I p) (dimension m I) (m+1) (Blocks.capacity (field m I p)) (2*(m+1)) (fun _ => true),
    Joined (paint (graph m I xs)) none l none ∧ colors l=used (graph m I xs) ∧
    Fits (field m I p) (fun _ => true) (ports l) (graph m I xs) h ∧
    Blocks.Attains (field m I p) (graph m I xs) h targetGamma := by
  obtain ⟨l,t,z⟩ := split (route p m xs)
  have c := complete (f:=field m I p) t
    (fun u k => by rw [z];exact in_used k) (service p full)
  have top : ((m+1:Nat):Rat)≤bucket := by rw [a,Rat.natCast_ofNat];exact Rat.le_refl
  have size : (ports l).length≤2*(m+1) := by
    rw [port_count,z]
    have n : (used (graph m I xs)).length≤(List.finRange (m+1)).length := List.length_filter_le ..
    rw [List.length_finRange] at n;omega
  obtain ⟨b,u,v,r⟩ := Blocks.cover_all (normal ..) (universalF (grid a p) top _ _) c size
  exact ⟨l,b,u,t,z,v,r⟩

def outputF (m : Nat) (I : Input n) (p : 0<upper I) :=
  let f := field m I p
  let t := Blocks.secondRows f (dimension m I) (m+1) (Blocks.capacity (field m I p)) (2*(m+1)) (fun _ => true)
  t.flatMap (fun h => (catalogue m I).map fun l => restore I (report I p h l))
def menuF (m : Nat) : Menu := fun i =>
  if p : 0<upper i.inp then outputF m i.inp p else []

theorem represents_allF (a : m+1=1000000) : represents (menuF m) := by
  intro i p xs cmp
  let I := i.inp
  obtain ⟨l,h,row,j,c,f,cost⟩ := chosenF a p cmp.full
  have nd : (colors l).Nodup := by rw [c];exact unique _
  have sub := (first_record (List.nodup_finRange (coreN I))
    ((l.map entry).flatMap (events I p h))).1
  obtain ⟨L,k,e,y⟩ := legs j rfl (ready a f j nd) (report I p h (l.map entry)) sub
  have w : Full (Offline2087.service L) := by rw [e];exact full_output f j nd
  rw [c] at y
  refine ⟨L,realize a y k w cost,?_⟩
  rw [e,menuF,dite_eq_left p]
  exact List.mem_flatMap.mpr ⟨h,row,List.mem_map.mpr ⟨_,enumerated I _ c,rfl⟩⟩
end Offline2087.Root
