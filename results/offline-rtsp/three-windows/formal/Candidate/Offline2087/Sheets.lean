import Candidate.Offline2087.Restrict
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota Island Rent


structure Patch (C V : Type) where
  area : Side V
  pins : Post C V
  old : Routes C V
  now : Routes C V

section
variable {C V : Type} (b : Routes C V) (l : List (Patch C V))
def old := b ++ l.flatMap Patch.old
def now := b ++ l.flatMap Patch.now
end
variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {f : Field C V} {g h b : Routes C V} {S T : Side V} {p q : Post C V}
    {i j : C} {x y : V} {e : C × Edge V} {u : Edge V} {r : C × V}
    {K Q : Nat} {A B : Rat}

variable {l : List (Patch C V)} {a : Patch C V}

structure Assembly (f : Field C V) (S : Side V) (p : Post C V)
    (g b : Routes C V) (l : List (Patch C V)) : Prop where
  legal : Legal f S p g
  original : g.Perm (old b l)
  same : ∀ a ∈ l, ∀ t∈l, ∀ x, a.area x=true → t.area x=true → a=t
  cover : ∀ x, S x=true ↔ ∃ a∈l, a.area x=true
  seam : ∀ a∈l, ∀ i x,
    x ∈ pins a.pins i ↔ a.area x=true ∧ x ∈ offered (pins p) (paint b) i
  proper : ∀ a∈l, Legal f a.area a.pins a.old
  obtained : ∀ a∈l, Fits f a.area a.pins a.old a.now

omit [DecidableEq V] in
theorem paint_perm (h : g.Perm b) (i : C) : (paint g i).Perm (paint b i) :=
  (h.filter (fun u : C × Edge V => decide (u.1=i))).map Prod.snd

omit [DecidableEq V] in
theorem old_iff : u∈paint (old b l) i ↔ u∈paint b i ∨ ∃ a∈l, u∈paint a.old i := by
  simp only [painted,old,List.mem_append,List.mem_flatMap]
omit [DecidableEq V] in
theorem now_iff : u∈paint (now b l) i ↔ u∈paint b i ∨ ∃ a∈l, u∈paint a.now i := by
  simp only [painted,now,List.mem_append,List.mem_flatMap]

theorem Assembly.source (w : Assembly f S p g b l) (i : C) (u : Edge V) :
    u∈paint g i ↔ u∈paint b i ∨ ∃ a∈l, u∈paint a.old i :=
  ((paint_perm w.original i).mem_iff).trans old_iff

theorem Assembly.parity (w : Assembly f S p g b l) (i : C) (x : V) :
    Network.odd x (paint (now b l) i)=Network.odd x (paint g i) := by
  rw [odd_perm (paint_perm w.original i),now,old,paint_join,paint_join,odd_join,odd_join]
  have a (r : List (Patch C V)) (sub : r ⊆ l) :
      Network.odd x (paint (r.flatMap Patch.now) i)=Network.odd x (paint (r.flatMap Patch.old) i) := by
    induction r with
    | nil => rfl
    | cons d r ih =>
      rw [List.flatMap_cons,List.flatMap_cons,paint_join,paint_join,odd_join,odd_join,
        (w.obtained d (sub (.head _))).parity,ih (fun _ m => sub (.tail _ m))]
  rw [a _ (fun _ m => m)]

omit [DecidableEq V] in
theorem preserved (k : x∈offered (pins p) (paint b) i) :
    x∈offered (pins p) (paint (now b l)) i := by
  rcases List.mem_append.mp k with m|m
  · exact List.mem_append_left _ m
  · exact List.mem_append_right _ (vertices_monotone (fun _ v => now_iff.mpr (.inl v)) m)

theorem Assembly.served (w : Assembly f S p g b l) (x) (k : S x=true) :
    Serves f p (now b l) x := by
  obtain ⟨a,m,u⟩ := (w.cover _).mp k
  obtain ⟨i,z,h⟩ := (w.obtained a m).valid.served x u
  refine ⟨i,z,?_⟩
  rcases List.mem_append.mp h with t|t
  · exact preserved ((w.seam a m i x).mp t).2
  · exact List.mem_append_right _ (vertices_monotone (fun _ n => now_iff.mpr (.inr ⟨a,m,n⟩)) t)

theorem Assembly.roads (w : Assembly f S p g b l) (m : e ∈ now b l) :
    S e.2.1=true ∧ S e.2.2=true := by
  rcases List.mem_append.mp m with u|u
  · exact w.legal.roads _ (w.original.mem_iff.mpr (List.mem_append_left _ u))
  · obtain ⟨a,h,t⟩ := List.mem_flatMap.mp u
    have d := (w.obtained _ h).valid.roads _ t
    exact ⟨(w.cover _).mpr ⟨a,h,d.1⟩,(w.cover _).mpr ⟨a,h,d.2⟩⟩

end Offline2087.Blocks
