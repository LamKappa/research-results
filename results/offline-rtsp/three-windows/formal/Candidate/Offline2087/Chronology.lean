import Candidate.Offline2087.RootRates
namespace Offline2087.Root
open OnlineRTSP OnlineRTSP.Network Blocks Quota Lattice

variable {m : Nat} {V : Type}

def available (g : Routes (Color m) V) (i : Color m) :=
  g.any fun e => decide (i.val≤e.1.val)
def used (g : Routes (Color m) V) := (List.finRange (m+1)).filter (available g)

theorem use_iff {g : Routes (Color m) V} {i : Color m} :
    i∈used g ↔ ∃ e∈g, i.val≤e.1.val := by
  simp only [used,List.mem_filter,List.mem_finRange,true_and,available,List.any_eq_true,decide_eq_true_eq]

theorem in_used {g : Routes (Color m) V} {e : Color m × Edge V} (u : e∈g) : e.1∈used g :=
  use_iff.mpr ⟨e,u,Nat.le_refl _⟩
theorem ordered (g : Routes (Color m) V) : (used g).Pairwise (fun i j => i.val<j.val) :=
  (List.pairwise_lt_finRange (m+1)).filter _

theorem unique (g : Routes (Color m) V) : (used g).Nodup :=
  (List.nodup_finRange _).filter _

def outside (i : Color m) (g : Routes (Color m) V) := g.filter fun e => decide (e.1≠i)

theorem sweep {g : Routes (Color m) V} (i : Color m)
    (k : g.Pairwise (fun e t => e.1.val≤t.1.val))
    (p : ∀ e ∈ g, i.val≤e.1.val) :
    g.map Prod.snd = paint g i++(outside i g).map Prod.snd := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    obtain ⟨q,t⟩ := List.pairwise_cons.mp k
    have z := ih t (fun d m => p d (.tail _ m))
    by_cases j : e.1=i
    · change _=paint ([e]++g) i++_
      rw [paint_join]
      have h : paint [e] i=[e.2] := by simp [paint,Blocks.select,j]
      have y : outside i (e::g)=outside i g := by simp [outside,j]
      rw [h,y,List.map_cons,z];rfl
    · have absent (v) (m : v∈e::g) : v.1≠i := by
        have u := p e (.head _)
        rcases List.mem_cons.mp m with rfl|m
        · exact j
        · intro k;have d := q v m;rw [k] at d;exact j (Fin.ext (Nat.le_antisymm d u))
      have a : paint (e::g) i=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr;intro v f
        exact absent _ (painted.mp f) rfl
      have b : outside i (e::g)=e::g :=
        List.filter_eq_self.mpr (fun _ t => decide_eq_true (absent _ t))
      rw [a,b,List.nil_append]

theorem sequence {l : List (Color m)} {g : Routes (Color m) V}
    (k : g.Pairwise (fun e t => e.1.val≤t.1.val))
    (t : l.Pairwise (fun i j => i.val<j.val))
    (valid : ∀ e∈g, e.1∈l) :
    l.flatMap (paint g)=g.map Prod.snd := by
  induction l generalizing g with
  | nil =>
    have e := List.eq_nil_iff_forall_not_mem.mpr
      (show ∀ e∈g, False from fun e k => by have := valid e k;contradiction)
    rw [e];rfl
  | cons i l ih =>
    obtain ⟨o,u⟩ := List.pairwise_cons.mp t
    have p (e) (m : e ∈ g) : i.val≤e.1.val := by
      rcases List.mem_cons.mp (valid _ m) with r|r
      · rw [r];omega
      · exact Nat.le_of_lt (o _ r)
    have w : ∀ e∈outside i g, e.1∈l := by
      intro e m
      obtain ⟨a,n⟩ := List.mem_filter.mp m
      exact (List.mem_cons.mp (valid _ a)).resolve_left (of_decide_eq_true n)
    have eq : l.flatMap (paint g) = l.flatMap (paint (outside i g)) := by
      rw [List.flatMap_def,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro j m
      have x : j≠i := by intro k;have t := o j m;rw [k] at t;omega
      unfold paint Blocks.select outside
      rw [List.filter_filter]
      apply congrArg (List.map Prod.snd)
      apply List.filter_congr;intro e _
      grind
    rw [List.flatMap_cons,eq,ih (g:=outside i g) (List.Pairwise.filter _ k) u w,sweep i k p]

variable {n : Nat} {I : Input n} {p : 0<upper I} {xs : Orders I}
theorem active (a : m+1=1000000) (p : 0<upper I) (xs : Orders I) {i : Color m}
    (member : i∈used (graph m I xs)) : relevant I xs (chrono I i) := by
  obtain ⟨q,v,t⟩ := use_iff.mp member
  obtain ⟨w,k,rfl⟩ := List.mem_map.mp v
  have n : 0≤w.departure := (journey_range (core I) none 0 xs _ k).1
  have z := (lattice_facts p).1
  exact ⟨w,k,by rw [←bin_clock a z n,chrono,end_order z];exact t⟩

theorem route (p : 0<upper I) (m : Nat) (xs : Orders I) :
    Trail none ((used (graph m I xs)).flatMap (paint (graph m I xs))) none := by
  have z := sequence (sorted p m xs) (ordered (graph m I xs)) (fun _ k => in_used k)
  rw [z,graph,List.map_map]
  exact trail (core I) none 0 xs
end Offline2087.Root
