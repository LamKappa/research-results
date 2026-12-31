import DD.Group
/-! The group count overhead from §1.1. A half-radius ball argument
on a rooted binary comparison, using its given physical routes, permits
the root to be joined to the remaining bundle without an additional cap. -/
namespace DD.Groups
open KSum Normalize Physical Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {w : E → ℝ} {r v : V} {R x y : ℝ} {U : Finset V}

def Apart (G : Network V E) (w : E → ℝ) (U : Finset V) (R : ℝ) :=
  ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ x, Route G w u v x → 2*R ≤ x

omit [DecidableEq V] in
theorem flipped (h : Route G w r v x) : Route G w v r x := by
  obtain ⟨A,h,p⟩ := h
  exact ⟨A,reversePath h,p⟩

omit [DecidableEq V] in
theorem near_path (p : ∀ i, 0 ≤ w i) (t : BTree V) (h : t.Routed (Route G w)) :
    Route G w t.root t.rep t.near :=
  t.near_routed (Route G w) (route_zero G w) (fun a b => route_add G w p a b) h

theorem disjoint_labels {i j : BTree V} (h : (i.labels ++ j.labels).Nodup) :
    Disjoint (Twig.labels i) (Twig.labels j) := by
  have a := List.disjoint_of_nodup_append h
  exact disjoint_left.mpr fun _ x y => a (List.mem_toFinset.mp x) (List.mem_toFinset.mp y)

theorem half_local {a b l m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (sep : 2*R ≤ (a+l)+(b+m)) :
    max 0 (R-l) + max 0 (R-m) ≤ a+b+max 0 (R-min (a+l) (b+m)) := by
  have h := le_max_right (0:ℝ) (R-min (a+l) (b+m))
  have k := le_max_left (0:ℝ) (R-min (a+l) (b+m))
  have g := min_le_left (a+l) (b+m)
  have r := min_le_right (a+l) (b+m)
  rcases le_total (R-l) 0 with p|p <;> rcases le_total (R-m) 0 with q|q
  · rw [max_eq_left p,max_eq_left q];linarith
  · rw [max_eq_left p,max_eq_right q];linarith
  · rw [max_eq_right p,max_eq_left q];linarith
  · rw [max_eq_right p,max_eq_right q];linarith

theorem cover_balls (p : ∀ i, 0 ≤ w i) (sep : Apart G w U R)
    (t : BTree V) (h : t.Routed (Route G w)) (nt : t.Nonneg)
    (nd : t.labels.Nodup) (sub : Twig.labels t ⊆ U) :
    (Twig.labels t).card*R ≤ t.cost + max 0 (R-t.near) := by
  induction t with
  | tip v =>
    rw [Twig.labels_tip,card_singleton,Nat.cast_one,one_mul,BTree.cost,BTree.near,
      sub_zero,zero_add]
    exact le_max_right ..
  | fork v i a j b il ir =>
    obtain ⟨hi,ha,hj,hb⟩ := h
    obtain ⟨ni,na,nj,nb⟩ := nt
    rw [BTree.labels] at nd
    have ds := disjoint_labels (i:=i) (j:=j) nd
    rw [Twig.labels_fork,union_subset_iff] at sub
    rw [List.nodup_append] at nd
    have u : i.rep ∈ Twig.labels i := List.mem_toFinset.mpr i.rep_mem
    have z : j.rep ∈ Twig.labels j := List.mem_toFinset.mpr j.rep_mem
    have ne : i.rep ≠ j.rep := by
      intro e; exact disjoint_left.mp ds u (e.symm ▸ z)
    have ei := route_add G w p ha (near_path p i hi)
    have ej := route_add G w p hb (near_path p j hj)
    have cut := sep _ (sub.1 u) _ (sub.2 z) ne _ (route_add G w p (flipped ei) ej)
    have m := half_local na nb cut
    rw [Twig.labels_fork,card_union_of_disjoint ds,Nat.cast_add,BTree.cost,BTree.near]
    linarith only [m,il hi ni nd.1 sub.1,ir hj nj nd.2.1 sub.2]

theorem mass_lower (p : ∀ i, 0 ≤ w i) (sep : Apart G w (insert r U) R)
    (ne : U.Nonempty) (nr : r ∉ U) {Q : Finset E}
    (ok : spans G Q (insert r U)) (nn : 0 ≤ R) : U.card * R ≤ bill w Q := by
  obtain ⟨t,u,h,hn,root,rt,le,nd,e⟩ := normalize p ne ok
  have st : Twig.labels t ⊆ insert r U := e.le.trans (subset_insert ..)
  have bound := cover_balls p sep t rt h nd st
  have rep : t.rep ∈ U := e ▸ (show t.rep ∈ Twig.labels t from List.mem_toFinset.mpr t.rep_mem)
  have diff : r ≠ t.rep := fun e => nr (e.symm ▸ rep)
  have z := sep r (mem_insert_self ..) _ (mem_insert_of_mem rep) diff _
    (route_add G w p root (near_path p t rt))
  have hi : max 0 (R-t.near) ≤ u := max_le hn (by linarith)
  rw [e] at bound
  linarith
end DD.Groups
