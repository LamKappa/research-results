import ST.Components
/-! Hypergraph rows in terms of actual families of disjoint blocks.
Every equality below goes in both directions, including the empty set. -/
namespace ST.Blocks
open KSum
variable {V : Type} [DecidableEq V]

structure Partition (T : Finset V) (P : Finset (Finset V)) : Prop where
  sub : ∀ B ∈ P, B ⊆ T
  nonempty : ∀ B ∈ P, B.Nonempty
  cover : ∀ v ∈ T, ∃ B ∈ P, v ∈ B
  disjoint : ∀ B ∈ P, ∀ C ∈ P, ∀ v ∈ B, v ∈ C → B = C

def hits (P : Finset (Finset V)) (Q : Finset V) :=
  P.filter fun B => ∃ v ∈ Q, v ∈ B

def block (T : Finset V) (p : V → V) (a : V) := T.filter fun v => p v = a
def blocks (T : Finset V) (p : V → V) := (T.image p).image (block T p)

variable {T Q : Finset V} {P : Finset (Finset V)}

theorem produces (T : Finset V) (p : V → V) : Partition T (blocks T p) := by
  constructor
  · intro B hB
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hB
    exact Finset.filter_subset _ _
  · intro B hB
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨v,Finset.mem_filter.mpr ⟨hv,rfl⟩⟩
  · intro v hv
    exact ⟨_,Finset.mem_image_of_mem (block T p) (Finset.mem_image_of_mem p hv),
      Finset.mem_filter.mpr ⟨hv,rfl⟩⟩
  · intro B h C k v hv h'
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp k
    exact congrArg (block T p) ((Finset.mem_filter.mp hv).2.symm.trans
      (Finset.mem_filter.mp h').2)

omit [DecidableEq V] in
theorem Partition.same (g : Partition T P) {B : Finset V} (h : B ∈ P)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) (C : Finset V) (hc : C ∈ P) :
    u ∈ C ↔ v ∈ C := by
  constructor
  · intro he
    rw [←g.disjoint B h C hc u hu he]
    exact hv
  · intro he
    rw [←g.disjoint B h C hc v hv he]
    exact hu

theorem every (g : Partition T P) : ∃ p : V → V, blocks T p = P := by
  let r (x y : T) := ∀ B ∈ P, x.val ∈ B ↔ y.val ∈ B
  have eqv : Equivalence r :=
    ⟨fun _ _ _ => Iff.rfl,fun h B k => (h B k).symm,
      fun h k B a => (h B a).trans (k B a)⟩
  obtain ⟨p,hp⟩ := partition_labels T r eqv
  have part (B : Finset V) (h : B ∈ P) (v : V) (hv : v ∈ B) :
      block T p (p v) = B := by
    have tv := g.sub B h hv
    ext u
    rw [block,Finset.mem_filter]
    constructor
    · rintro ⟨a,e⟩
      exact ((hp ⟨u,a⟩ ⟨v,tv⟩).mp e B h).mpr hv
    · intro uB
      have tu := g.sub B h uB
      exact ⟨tu,(hp ⟨u,tu⟩ ⟨v,tv⟩).mpr (g.same h uB hv)⟩
  refine ⟨p,?_⟩
  ext B
  constructor
  · intro hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨C,k,b⟩ := g.cover v hv
    rw [part C k v b]
    exact k
  · intro h
    obtain ⟨v,hv⟩ := g.nonempty B h
    exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem p (g.sub B h hv),part B h v hv⟩

theorem hit_count (p : V → V) (sub : Q ⊆ T) :
    (hits (blocks T p) Q).card = parts Q p := by
  have e : hits (blocks T p) Q = (Q.image p).image (block T p) := by
    ext B
    constructor
    · intro hb
      obtain ⟨k,v,hv,vb⟩ := Finset.mem_filter.mp hb
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp k
      exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨v,hv,
        (Finset.mem_filter.mp vb).2⟩,rfl⟩
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem (block T p)
        (Finset.mem_image_of_mem p (sub hv)),v,hv,Finset.mem_filter.mpr ⟨sub hv,rfl⟩⟩
  rw [e,parts]
  apply Finset.card_image_iff.mpr
  intro a ha b _ h
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
  have t : v ∈ block T p b := h ▸ (show v ∈ block T p (p v) from
    Finset.mem_filter.mpr ⟨sub hv,rfl⟩)
  exact (Finset.mem_filter.mp t).2

theorem count (T : Finset V) (p : V → V) : (blocks T p).card = parts T p := by
  have h := produces T p
  have eq : hits (blocks T p) T = blocks T p := by
    apply Finset.filter_true_of_mem
    intro B hb
    obtain ⟨v,hv⟩ := h.nonempty B hb
    exact ⟨v,h.sub B hb hv,hv⟩
  rw [←hit_count p (Finset.Subset.refl T),eq]

end ST.Blocks
