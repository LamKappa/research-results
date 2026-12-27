import Candidate.Offline2087.Seeds
namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network Quota Payment

variable {V : Type} {vs : List V} {o : V} {z : List (Lot V)}
    {p : V → Rat} {lam : Rat} {X C S : Side V} {t : Lot V} {a : Parts V}

def compatible (z : List (Lot V)) (C : Side V) :=
  ∀ u ∈ z, inhabited u.side ∧ (contained u.side C ∨ disjoint u.side C)

def laminar (z : List (Lot V)) (a : Parts V) :=
  ∀ C ∈ a, compatible z C

theorem inside_full (all : ∀ v, v ∈ vs) (C S : Side V) :
    inside vs C S=true ↔ contained C S :=
  (inside_iff ..).trans ⟨fun h x => h x (all x),fun h x _ => h x⟩

theorem inside_disjoint (all : ∀ v, v ∈ vs) (m : inhabited X) (d : disjoint X C) :
    inside vs X C=false := by
  obtain ⟨v,h⟩ := m
  have k := d v h
  by_cases t : inside vs X C=true
  · have p := (inside_full all _ _).mp t v h;grind
  · grind

theorem outside_sum (all : ∀ v, v ∈ vs) (C S : Side V) (c : compatible z C)
    (b : contained C S) :
    debt vs z S = debt vs z C + debt vs z (except S C) := by
  unfold debt;rw [←sumOn_add];apply sumOn_congr
  intro u m
  obtain ⟨k,l⟩ := c u m
  rcases l with n|d
  · have h : disjoint u.side (except S C) := fun v a => by simp [except,n v a]
    rw [inside_disjoint all k h,ite_eq_left ((inside_full all _ _).mpr (trans n b)),
      ite_eq_left ((inside_full all _ _).mpr n)]
    grind
  · have h : inside vs u.side S=true ↔ inside vs u.side (except S C)=true := by
      rw [inside_full all,inside_full all]
      exact ⟨fun t v x => by simp [except,t v x,d v x],
        fun t v x => (Bool.and_eq_true _ _ |>.mp (t v x)).1⟩
    rw [inside_disjoint all k d];grind

theorem outside_cost (vs : List V) (p : V → Rat) (b : contained C S) :
    region vs p S = region vs p C + region vs p (except S C) := by
  unfold region;rw [←sumOn_add];apply sumOn_congr
  intro x _
  have := b x;unfold except;grind

theorem extend_budget (all : ∀ v, v ∈ vs) (a : Budget vs o z p lam)
    (c : compatible z t.side) (nn : 0 ≤ t.amount)
    (room : t.side o=false → t.amount + debt vs z t.side ≤ lam*region vs p t.side) :
    Budget vs o (t::z) p lam := by
  constructor
  · intro u h
    rcases List.mem_cons.mp h with rfl|m
    · exact nn
    · exact a.nn u m
  · intro S r
    change (if inside vs t.side S then t.amount else 0)+debt vs z S ≤ _
    split
    · next k =>
      have l := (inside_full all _ _).mp k
      have u : t.side o=false := by have := l o;grind
      have d := a.localBound (except S t.side) (by simp [except,r])
      have e := room u
      rw [outside_sum all t.side S c l,outside_cost vs p l]
      grind
    · rw [Rat.zero_add];exact a.localBound _ r

theorem debt_cons (all : ∀ v, v ∈ vs) (v : inhabited t.side) (d : disjoint t.side C) :
    debt vs (t::z) C = debt vs z C := by
  change (if inside vs t.side C then t.amount else 0)+debt vs z C = _
  rw [inside_disjoint all v d];simp [Rat.zero_add]

theorem extend_group (all : ∀ v, v ∈ vs) (a₀ : Budget vs o z p lam)
    (h : Partition a) (c : laminar z a) (b : Parts V) (sub : b.Sublist a)
    {dt : Rat} (nn : 0 ≤ dt)
    (room : ∀ C ∈ b, C o=false → dt + debt vs z C ≤ lam*region vs p C) :
    Budget vs o ((Segment.mk b dt).lots ++ z) p lam ∧
    laminar ((Segment.mk b dt).lots ++ z) a ∧
    ∀ C ∈ a, debt vs ((Segment.mk b dt).lots ++ z) C =
      (if b.any (fun U => inside vs U C) then dt else 0)+debt vs z C := by
  induction b with
  | nil =>
    refine ⟨a₀,c,?_⟩
    intro C _
    change _ = 0+debt vs z C
    rw [Rat.zero_add];rfl
  | cons X l ih =>
    have x := sub.subset (List.mem_cons_self ..)
    have ne := h.nonempty X x
    have nd := (List.nodup_cons.mp (h.nodup.sublist sub)).1
    have t : l.Sublist a := (show l.Sublist (X::l) from .cons X (List.Sublist.refl _)).trans sub
    obtain ⟨k,g,e⟩ := ih t (fun C m => room _ (.tail _ m))
    let z' := (Segment.mk l dt).lots ++ z
    have low : l.any (fun U => inside vs U X)=false := by
      rw [List.any_eq_false]
      intro U m
      have d := h.sep (t.subset m) x (fun q => nd (q ▸ m))
      exact Bool.eq_false_iff.mp (inside_disjoint all (h.nonempty _ (t.subset m)) d)
    have price : debt vs z' X=debt vs z X := by
      unfold z';rw [e X x,low];simp [Rat.zero_add]
    have trial : Budget vs o (⟨X,dt⟩::z') p lam := by
      refine extend_budget all k (g _ x) nn ?_
      intro z0
      change dt+debt vs z' X ≤ _
      rw [price];exact room _ (.head _) z0
    refine ⟨trial,?_,?_⟩
    · intro C m t w
      rcases List.mem_cons.mp w with rfl|q
      · refine ⟨ne,?_⟩
        by_cases e : X=C
        · exact .inl (by subst C;exact fun _ a => a)
        · exact .inr (h.sep x m e)
      · exact g _ m t q
    · intro C m
      change (if inside vs X C then dt else 0)+debt vs z' C=_
      rw [List.any_cons]
      by_cases d : X=C
      · subst C
        have r : inside vs X X=true := (inside_full all _ _).mpr (fun _ m => m)
        simp only [r,price,Bool.true_or,ite_true]
      · have r := inside_disjoint all ne (h.sep x m d)
        unfold z';rw [e C m,r];simp [Rat.zero_add]

theorem laminar_fused {e : Edge V} {X Y : Side V} {l : Parts V}
    (k : Merge a e X Y l) (h : laminar z a) : laminar z (fuse a e) := by
  rw [k.next];intro C m t u
  rcases List.mem_cons.mp m with rfl|p
  · have v := h _ k.pair.1 t u
    have w := h _ k.pair.2 t u
    refine ⟨v.1,?_⟩
    rcases v.2 with s|s
    · exact .inl (fun x m => by simp [join,s _ m])
    rcases w.2 with r|r
    · exact .inl (fun x m => by simp [join,r _ m])
    exact .inr (fun x m => by simp [join,s _ m,r _ m])
  · exact h _ (k.old_member p) _ u

end Offline2087.Growth
