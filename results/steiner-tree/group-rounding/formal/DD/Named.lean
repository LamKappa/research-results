import DD.Target
import KSum.Output

/-! Relation to an arbitrary finite undirected network. Vertex names and
edge IDs are independent. Only their binary encodings enter the machine.
In particular relabelling never identifies parallel edges. -/
namespace DD.Names
open KSum Physical Finset
noncomputable section
variable {V E X Y : Type} [DecidableEq V] [DecidableEq E] [DecidableEq X] [DecidableEq Y]
  {G : Network V E} {H : Network X Y} {T : Finset V} {F : Finset E}
  {p : E → ℝ} {q : Y → ℝ}

omit [DecidableEq V] [DecidableEq X] in
theorem send (s : Relabel G H) (m : spans G F T) :
    spans H (F.map s.e.toEmbedding) (T.map s.v.toEmbedding) := by
  intro x a y b
  obtain ⟨i,u,rfl⟩ := mem_map.mp a
  obtain ⟨j,v,rfl⟩ := mem_map.mp b
  exact s.walk (m i u j v)

omit [DecidableEq E] [DecidableEq Y] in
theorem on_edges (s : Relabel G H) (F : Finset E) (q : X × X → X)
    (p : V × V → V) (h : ∀ i, q (H.ends (s.e i)) = s.v (p (G.ends i))) :
    (F.map s.e.toEmbedding).image (fun i => q (H.ends i)) =
      (F.image (fun i => p (G.ends i))).map s.v.toEmbedding := by
  ext x
  simp only [mem_image,mem_map]
  constructor
  · rintro ⟨i,⟨e,m,rfl⟩,v⟩
    exact ⟨_,⟨e,m,rfl⟩,(h e).symm.trans v⟩
  · rintro ⟨y,⟨e,m,rfl⟩,v⟩
    exact ⟨_,⟨e,m,rfl⟩,(h e).trans v⟩

theorem physical (s : Relabel G H) (m : Tree G T F) :
    Tree H (T.map s.v.toEmbedding) (F.map s.e.toEmbedding) := by
  refine ⟨send s m.1,s.forest m.2.1,?_,?_⟩
  · rw [vertices,on_edges s F Prod.fst Prod.fst (fun i => by rw [s.ends]),
      on_edges s F Prod.snd Prod.snd (fun i => by rw [s.ends]),← map_union,← map_union]
    exact send s m.2.2.1
  · intro size
    rw [card_map] at size
    rw [m.2.2.2 size,map_empty]

theorem transfer (s : Relabel G H) (h : ∀ e, q (s.e e) = p e) (b : Quality G T p F) :
    Quality H (T.map s.v.toEmbedding) q (F.map s.e.toEmbedding) := by
  obtain ⟨tree,opt,⟨⟨A,u,e⟩,z⟩,zero,strict⟩ := b
  refine ⟨physical s tree,opt,⟨⟨_,send s u,(s.bill h A).trans e⟩,?_⟩,?_,?_⟩
  · rintro _ ⟨B,w,rfl⟩
    have v := send s.inv w
    simp only [Relabel.inv,Relabel.unmap] at v
    have fee : ∀ i, p (s.inv.e i) = q i := by
      intro i;obtain ⟨j,rfl⟩ := s.e.surjective i
      rw [h];simp [Relabel.inv]
    exact z ⟨_,v,s.inv.bill fee B⟩
  · rw [s.bill h];exact zero
  · rw [s.bill h];exact strict

variable {n m : ℕ}
def numbered (G : Network V E) (cost : E → ℚ) (ts : List V)
    (a : V ≃ Fin n) (b : E ≃ Fin m) : Input :=
  ⟨n,List.ofFn (Representation.arc G cost a b),ts.map a⟩

omit [DecidableEq V] [DecidableEq E] in
theorem numbered_ok (G : Network V E) (cost : E → ℚ) (ts : List V)
    (a : V ≃ Fin n) (b : E ≃ Fin m) : valid (numbered G cost ts a b) := by
  intro i
  change Fin (List.ofFn (Representation.arc G cost a b)).length at i
  change 0 < ((List.ofFn (Representation.arc G cost a b)).get i).2.2
  rw [List.get_ofFn]
  exact Rat.den_pos _

def read (G : Network V E) (cost : E → ℚ) (ts : List V) (a : V ≃ Fin n) (b : E ≃ Fin m)
    (y : List Bool) : Prop :=
  let e := Representation.number G cost a b
  (y = [false] ↔ ¬∃ F, spans G F ts.toFinset) ∧
  ((∃ F, spans G F ts.toFinset) →
    ∃ l : List (Edges (numbered G cost ts a b)), l.Nodup ∧
      y = true :: Wire.natCodec.list.put (l.map Fin.val) ∧ parse y = some (l.map Fin.val) ∧
      Quality G ts.toFinset (fun i => (cost i:ℝ)) (l.toFinset.map e.symm.toEmbedding))

theorem restore (G : Network V E) (cost : E → ℚ) (ts : List V) (a : V ≃ Fin n)
    (b : E ≃ Fin m) (p : ∀ e, 0 ≤ cost e) (y : List Bool)
    (ok : Output (numbered G cost ts a b) y) : read G cost ts a b y := by
  let g := numbered G cost ts a b
  let witness := Representation.explicit G ts cost 1 1 1 a b p
  let x : Relabel G (graph g) := witness.toRelabel
  have eq : ts.toFinset.map x.v.toEmbedding = g.2.2.toFinset := by
    change ts.toFinset.map a.toEmbedding = (ts.map a).toFinset
    ext
    simp only [List.mem_toFinset,Finset.mem_map,List.mem_map]
    rfl
  have he : g.2.2.toFinset.map x.inv.v.toEmbedding = ts.toFinset := by
    rw [←eq];exact Relabel.unmap ..
  have pos : (∃ F, spans G F ts.toFinset) ↔ ∃ F, spans (graph g) F g.2.2.toFinset := by
    rw [←eq]
    constructor
    · rintro ⟨P,h⟩;exact ⟨_,send x h⟩
    · rintro ⟨P,h⟩
      have v := send x.inv h
      rw [show x.inv.v = x.v.symm from rfl,Relabel.unmap] at v
      exact ⟨_,v⟩
  refine ⟨ok.1.trans (not_congr pos.symm),?_⟩
  intro k
  obtain ⟨l,t,u,v,s⟩ := ok.2 (pos.mp k)
  have h : ∀ i, (cost (x.inv.e i):ℝ) = price g i := by
    intro i
    obtain ⟨i,rfl⟩ := x.e.surjective i
    have f : price g (x.e i) = cost i := witness.price i
    rw [f,show x.inv.e = x.e.symm from rfl,Equiv.symm_apply_apply]
  have answer := transfer (T:=g.2.2.toFinset) (p:=fun e => (price g e:ℝ))
    (q:=fun e => (cost e:ℝ)) x.inv h s
  rw [he] at answer
  exact ⟨l,t,u,v,answer⟩
end
end DD.Names
