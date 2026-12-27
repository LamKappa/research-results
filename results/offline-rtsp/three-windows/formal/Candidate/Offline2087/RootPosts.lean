import Candidate.Offline2087.Stops
import Candidate.Offline2087.FullCatalogue
namespace Offline2087.Root
open OnlineRTSP OnlineRTSP.Network Blocks Quota Lattice


section
variable {V C : Type} [DecidableEq C] [DecidableEq V]
    {l : Stops C V} {a b : V} {g : Routes C V} {i : C} {f : Field C V}
theorem complete (h : Joined (paint g) a l b)
    (avail : ∀ e∈g, e.1∈colors l)
    (visits : ∀ x, ∃ i, rank f (f.due x)≤rank f i ∧ x∈vertices (paint g i)) :
    Blocks.Legal f (fun _ => true) (ports l) g := by
  have blocks (j : C) : attached (pins (ports l) j) (paint g j) ∧
      ∀ x, odd x (paint g j)=true → x∈pins (ports l) j := by
    by_cases m : j ∈ colors l
    · obtain ⟨⟨k,x,y⟩,t,e⟩ := List.mem_map.mp m
      change k=j at e;subst k
      have p := h.trails t
      refine ⟨fun S n c => (p.reaches S (n x (port_iff.mpr ⟨_,t,.inl rfl⟩)) c).2,?_⟩
      intro z u
      rw [p.odd z,endsOdd] at u
      apply port_iff.mpr;refine ⟨(x,y),t,?_⟩
      dsimp only;grind
    · have t : paint g j=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x w;exact m (avail (j,x) (painted.mp w))
      rw [t]
      exact ⟨fun _ _ _ _ u => False.elim (by contradiction),fun _ u => False.elim (by contradiction)⟩
  refine ⟨fun _ _ => rfl,fun _ _ => ⟨rfl,rfl⟩,?_,fun i => (blocks i).1,fun i => (blocks i).2⟩
  intro v _;obtain ⟨i,k,y⟩ := visits v
  exact ⟨i,k,List.mem_append_right _ y⟩
end

variable {m n : Nat} {I : Input n} {p : 0<upper I} {xs : Orders I}
    {i j : Color m} {e : Hop (coreN I)}

theorem chosen (a : m+1=1000000) (p : 0<upper I) (full : Full xs) :
    ∃ l : Stops (Color m) (SiteOf I), ∃ h∈
      Blocks.rows (field m I p) (dimension m I) (m+1) (Blocks.capacity (field m I p)) (2*(m+1)) (fun _ => true),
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
  obtain ⟨b,u,v,r⟩ := full_table (grid a p) top _ _ _ _ c size
  exact ⟨l,b,u,t,z,v,r⟩
end Offline2087.Root
