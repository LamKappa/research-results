import ST.Assembly
/-! Separation of sites follows from two protected levels after a
selection and an unmarked spine after each of the four grandchildren. -/
namespace ST.Branch
variable {V : Type} [DecidableEq V]
structure Located (t : Branch V) (up : V) (x : Mode V V) : Prop where
  keys : ∀ z ∈ x.keys, z∈t.names ∨ z=up ∧ ¬t.Safe
  area : x.area ⊆ t.edges
  quiet : t.clear → ∀ z ∈ x.area, z ∉ t.trail
  clear : t.ready → t.root ∉ x.keys ∧ ∀ z ∈ x.area, z∉t.halo

variable {t l r : Branch V} {u v : V} {a b : ℝ} {m : Mark} {i j : ℕ}
    {x y : Mode V V} {w : World V}

theorem Located.inner (h : Located t u x) (t0 : t.Safe) : x.keys ⊆ t.names :=
  fun _ k => (h.keys _ k).resolve_right (fun f => f.2 t0)

theorem Located.left (h : Located l v x) (f : (node v m l a r b).Fresh) (u : V) :
    Located (node v m l a r b) u x := by
  have n {z} (k : z∈x.area) : z∈l.names := l.edges_sub (h.area k)
  have zv {z} (k : z∈x.area) : z≠v := fun eq => f.left (eq ▸ n k)
  refine ⟨?_,h.area.trans (l.edges_sub.trans Finset.subset_union_left),?_,?_⟩
  · intro z hz
    apply Or.inl
    rcases h.keys _ hz with k|⟨e,_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ k)
    exact Finset.mem_insert.mpr (.inl e)
  · intro c z hz k
    exact (List.mem_cons.mp k).elim (zv hz) (h.quiet c.2 z hz)
  intro c
  refine ⟨fun k => f.left (h.inner c.2.1.safe k),?_⟩
  intro z hz k
  rcases List.mem_append.mp ((List.mem_cons.mp k).resolve_left (zv hz)) with kl|kr
  · exact h.quiet c.2.1 _ hz kl
  exact Finset.disjoint_left.mp f.split (n hz) (trail_in kr)

theorem Located.right (h : Located r v x) (f : (node v m l a r b).Fresh) (u : V) :
    Located (node v m l a r b) u x := by
  have n {z} (k : z∈x.area) : z∈r.names := r.edges_sub (h.area k)
  have zv {z} (k : z∈x.area) : z≠v := fun eq => f.right (eq ▸ n k)
  have off {z} (k : z∈x.area) (kl : z∈l.trail) :=
    Finset.disjoint_right.mp f.split (n k) (trail_in kl)
  refine ⟨?_,h.area.trans (r.edges_sub.trans Finset.subset_union_right),?_,?_⟩
  · intro z hz
    apply Or.inl
    rcases h.keys _ hz with k|⟨e,_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ k)
    exact Finset.mem_insert.mpr (.inl e)
  · intro _ z hz k
    exact (List.mem_cons.mp k).elim (zv hz) (off hz)
  intro c
  refine ⟨fun k => f.right (h.inner c.2.2.safe k),?_⟩
  intro z hz k
  exact (List.mem_append.mp ((List.mem_cons.mp k).resolve_left (zv hz))).elim
    (off hz) (h.quiet c.2.2 _ hz)

theorem Located.siblings (f : (node v m l a r b).Fresh) (safe : l.Safe)
    (hx : Located l v x) (hy : Located r v y) : Apart x y := by
  refine ⟨Finset.disjoint_left.mpr ?_,
    f.split.mono (hx.area.trans l.edges_sub) (hy.area.trans r.edges_sub)⟩
  intro z zx zy
  have d := hx.inner safe zx
  exact (hy.keys z zy).elim (Finset.disjoint_left.mp f.split d)
    (fun e => f.left (e.1 ▸ d))

theorem install_keys :
    (install v u l a r b i j).keys = {v,u,l.root,r.root} := by
  ext x
  simp [Mode.keys,roles,install,ids]

theorem install_loc :
    Located (node v (.discount i j) l a r b) u (install v u l a r b i j) := by
  refine ⟨?_,fun _ => Site.names,?_,?_⟩
  · intro z hz
    rw [install_keys] at hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|eq|eq
    · exact .inl (Finset.mem_insert_self ..)
    · exact .inr ⟨rfl,fun h => h i j rfl⟩
    · exact .inl (Finset.mem_insert_of_mem (Finset.mem_union_left _ (eq.symm ▸ l.root_in)))
    · exact .inl (Finset.mem_insert_of_mem (Finset.mem_union_right _ (eq.symm ▸ r.root_in)))
  · simp [clear]
  simp [ready]

theorem install_small (hi : i<4) (hj : j<4) : Small (install v u l a r b i j) := by
  constructor
  · simp only [install];omega
  intro z
  simp only [install,Obs.lock]
  split_ifs <;>omega

theorem Site.apart_left (s : Site w v u l a r b i j) (h : Located l v x) :
    Apart (install v u l a r b i j) x := by
  have inside := h.inner s.top.1.clean.safe
  have out : u ∉ l.names := fun z => Finset.disjoint_left.mp s.env.dis
    (Finset.mem_singleton_self _) (Finset.mem_insert_of_mem (Finset.mem_union_left _ z))
  refine ⟨Finset.disjoint_left.mpr ?_,Finset.disjoint_left.mpr ?_⟩
  · intro z hz k
    rw [install_keys] at hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with e|e|e|e
    · exact s.env.fresh.left (e ▸ inside k)
    · exact out (e ▸ inside k)
    · exact (h.clear s.top.1).1 (e ▸ k)
    exact Finset.disjoint_right.mp s.env.fresh.split r.root_in (e ▸ inside k)
  intro z hz k
  exact (area_iff.mp hz).elim ((h.clear s.top.1).2 _ k) fun d =>
    Finset.disjoint_left.mp s.env.fresh.split (l.edges_sub (h.area k)) (halo_in d)

theorem Site.apart_right (s : Site w v u l a r b i j) (h : Located r v x) :
    Apart (install v u l a r b i j) x := by
  have inside := h.inner s.top.2.1.clean.safe
  have out : u ∉ r.names := fun z => Finset.disjoint_left.mp s.env.dis
    (Finset.mem_singleton_self _) (Finset.mem_insert_of_mem (Finset.mem_union_right _ z))
  refine ⟨Finset.disjoint_left.mpr ?_,Finset.disjoint_left.mpr ?_⟩
  · intro z hz k
    rw [install_keys] at hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with e|e|e|e
    · exact s.env.fresh.right (e ▸ inside k)
    · exact out (e ▸ inside k)
    · exact Finset.disjoint_left.mp s.env.fresh.split l.root_in (e ▸ inside k)
    exact (h.clear s.top.2.1).1 (e ▸ k)
  intro z hz k
  exact (area_iff.mp hz).elim
    (fun d => Finset.disjoint_right.mp s.env.fresh.split (r.edges_sub (h.area k)) (halo_in d))
    ((h.clear s.top.2.1).2 _ k)

end ST.Branch
