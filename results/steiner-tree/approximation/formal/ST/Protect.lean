import ST.Ribbon
namespace ST.Branch
open Deal
variable {V : Type} [DecidableEq V]
    {w : World V} {t l r : Branch V} {up v : V} {A G : Finset V}
    {s n : ℕ} {p : ℝ} {x : Reading V}

theorem Fresh.runners_nd (f : t.Fresh) : t.runners.Nodup := by
  induction t with
  | leaf => simp [runners]
  | node _ _ _ _ _ _ il _ =>
    exact List.nodup_cons.mpr ⟨fun a => f.left ((forks_sub _) (runner_in a)),il f.1⟩

theorem Entry.protected (e : Entry w t up none {v}) (h : t.clear)
    (vG : v ∈ G) (covered : ∀ i ∈ t.runners.take n, i∈G)
    (j : x ∈ Branch.beam s t 2 p) :
    min (n+1) (x.obs.h-1) ≤ (w.on x.key ∩ G).card := by
  obtain ⟨k,hk,hk',a,_⟩ := e.beam h j
  let m := min n k
  have incl (x : ℕ) (hx : m≤x) {i : V} (hi : i ∈ t.runners.take m) :
      i ∈ t.runners.take x := by
    have hi' : i ∈ (t.runners.take x).take m := by rw [List.take_take,min_eq_left hx];exact hi
    exact List.mem_of_mem_take hi'
  have sub : insert v (t.runners.take m).toFinset ⊆ w.on x.key ∩ G := by
    rw [a]
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | z
    · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_singleton_self _),vG⟩
    have b := List.mem_toFinset.mp z
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr
      (incl _ (min_le_right _ _) b)),covered i (incl _ (min_le_left _ _) b)⟩
  have nv : v ∉ (t.runners.take m).toFinset := fun z =>
    Finset.disjoint_left.mp e.dis (Finset.mem_singleton_self _)
      (t.forks_sub (runner_in (List.mem_of_mem_take (List.mem_toFinset.mp z))))
  apply le_trans _ (Finset.card_le_card sub)
  rw [Finset.card_insert_of_notMem nv,List.toFinset_card_of_nodup (show (t.runners.take m).Nodup from e.fresh.runners_nd.take),
    List.length_take,hk]
  unfold m;omega

theorem Entry.runners_use (e : Entry w t up none A) (h : t.clear)
    (hv : v ∈ t.runners) : ∃ x ∈ t.trail, v ∈ w.on x := by
  induction t generalizing up A with
  | leaf => simp [runners] at hv
  | node x m l a r b il _ =>
    obtain ⟨rfl,h⟩ := h
    have g : Entry w l x none (insert x A) := e.left
    rcases List.mem_cons.mp hv with rfl|z
    · have z : l.root ∈ l.trail := by cases l <;> simp [trail,root]
      exact ⟨l.root,List.mem_cons_of_mem _ z,by rw [g.raw_on];simp⟩
    obtain ⟨i,u,k⟩ := il g h z
    exact ⟨i,List.mem_cons_of_mem _ u,k⟩

theorem Entry.guard_use (e : Entry w t up none A) (h : t.ready)
    (hv : v ∈ t.guards n) : ∃ x ∈ t.halo, v ∈ w.on x := by
  cases t with
  | leaf => simp [guards] at hv
  | node x m l a r b =>
    obtain ⟨rfl,_,hr⟩ := h
    have g : Entry w r x none {x} := e.right
    obtain ⟨i,u,k⟩ := g.runners_use hr (List.mem_of_mem_take hv)
    exact ⟨i,List.mem_cons_of_mem _ (List.mem_append.mpr (.inr u)),k⟩

theorem Entry.wing_load (e : Entry w t up none A) (h : t.ready)
    (j : x∈wingList s t p) :
    (w.on x.key).card = if x.obs.h=1 then A.card else
      (if x.obs.s=s then A.card else 0)+(x.obs.h-1) := by
  cases t with
  | leaf v =>
    rw [wingList,List.mem_singleton] at j
    subst x
    exact congrArg Finset.card e.raw_on
  | node v m l a r b =>
    obtain ⟨rfl,fl,fr⟩ := h
    rcases List.mem_cons.mp j with rfl|j
    · exact congrArg Finset.card e.raw_on
    rcases List.mem_append.mp j with j|j
    · have g : Entry w l v none (insert v A) := e.left
      obtain ⟨n,k,_,_,z⟩ := g.beam fl j
      have nv : v∉A := e.missing
      rw [k,ite_eq_right (by omega),ite_eq_left (beam_shape j).1,z,
        Finset.card_insert_of_notMem nv];omega
    have g : Entry w r v none {v} := e.right
    obtain ⟨n,k,_,_,z⟩ := g.beam fr j
    rw [k,ite_eq_right (by omega),(beam_shape j).1,ite_eq_right (by omega),z,
      Finset.card_singleton];omega

theorem Entry.underlying (e : Entry w t up none A) (h : t.ready)
    (nonempty : A.Nonempty) (sub : A⊆G) (top : t.root∈G)
    (gd : ∀ i∈t.guards n, i∈G) (j : x∈wingList s t p) :
    (if x.obs.s=s then 1 else min (n+1) (x.obs.h-1)) ≤ (w.on x.key ∩ G).card := by
  have z : 1≤(A ∩ G).card := by rw [Finset.inter_eq_left.mpr sub];exact Finset.card_pos.mpr nonempty
  have tmp (k : x=⟨t.root,1,s,p⟩) : (if x.obs.s=s then 1 else min (n+1) (x.obs.h-1)) ≤
      (w.on x.key ∩ G).card := by
    rw [k];simpa only [e.raw_on,ite_true] using z
  cases t with
  | leaf => exact tmp (List.mem_singleton.mp j)
  | node v m l a r b =>
    obtain ⟨rfl,fl,fr⟩ := h
    rcases List.mem_cons.mp j with j|j
    · exact tmp j
    rcases List.mem_append.mp j with j|j
    · have g : Entry w l v none (insert v A) := e.left
      obtain ⟨k,_,_,eq,_⟩ := g.beam fl j
      rw [ite_eq_left (beam_shape j).1,eq]
      exact Finset.card_pos.mpr ⟨v,Finset.mem_inter.mpr ⟨Finset.mem_union_left _
        (Finset.mem_insert_self ..),top⟩⟩
    have g : Entry w r v none {v} := e.right
    rw [(beam_shape j).1,ite_eq_right (by omega)]
    exact g.protected fr top gd j
end ST.Branch
