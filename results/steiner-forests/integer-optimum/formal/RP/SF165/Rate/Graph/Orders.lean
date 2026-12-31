import RP.SF165.Rate.Graph.Freedom
import RP.SF165.Rate.Graph.JointRank
import RP.SF165.Rate.Graph.View

/-! One globally fixed selection. The direction demanded by a public row
selects the *opposite* port on every incident side. Designated walls need
no choice, since both of their ports are usable. -/
namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical
variable {X E M : Type} [AddCommGroup M] [Module Bit M]
  [DecidableEq X] [DecidableEq E] [Fintype E] {G : Ends X E} {v : E → M}
  {h i j : E} {W : Submodule Bit M} {Ask : M → Prop} {p : Selection G h}

def OneSide (v : E → M) (h : E) (W : Submodule Bit M) (Ask : M → Prop) :=
  ∀ i j,Free v h W i → v i+v j=v h → Ask (v i) → ¬ Ask (v j)

structure Orders (G : Ends X E) (v : E → M) (h : E) (W : Submodule Bit M)
    (Ask : M → Prop) (p : Selection G h) : Prop where
  placed : ∀ Z : Zone G h,Z.Order (p Z)
  opposite : ∀ (Z : Zone G h) (r : Bool) i j,Free v h W i → Ask (v i) →
    v i + v j = v h → j ∈ Z.ports r → p Z r=j

theorem Code.orders (c : Code G v) (ho : OneSide v h W Ask) :
    ∃ p : Selection G h,Orders G v h W Ask p := by
  have take (Z : Zone G h) (r : Bool) :
      ∃ k ∈ Z.ports r,∀ i j, Free v h W i → Ask (v i) →
        v i + v j = v h → j ∈ Z.ports r → k=j := by
    by_cases he : ∃ i j,Free v h W i ∧ Ask (v i) ∧ v i + v j = v h ∧ j ∈ Z.ports r
    · obtain ⟨a,b,ha,hb,hab,hb'⟩ := he
      refine ⟨b,hb',?_⟩
      intro i j _ hi hij hj
      by_contra hn
      have hd := Zone.port_diff c hb' hj hn
      have eq : v i = v b := add_right_cancel (hij.trans hd.symm)
      exact ho a b ha hab hb (eq ▸ hi)
    obtain ⟨f,hf⟩ := Z.order_exists
    exact ⟨f r,hf r,fun i j ha hb hc hd => (he ⟨i,j,ha,hb,hc,hd⟩).elim⟩
  choose p hp using take
  exact ⟨p,fun Z r => (hp Z r).1,fun Z r => (hp Z r).2⟩

theorem Orders.usable (ho : Orders G v h W Ask p) (hw : v h ∈ W)
    {Z : Zone G h} {r : Bool} (he : v i+v j=v h) (hp : j ∈ Z.ports r)
    (ha : v i ∈ W ∨ Ask (v i)) : Z.Usable v W (p Z) r j := by
  by_cases hi : v i ∈ W
  · exact ⟨hp,.inl ((Zone.partners hw he).mp hi)⟩
  exact ⟨hp,.inr (ho.opposite Z r i j ⟨⟨j,he⟩,hi⟩ (ha.resolve_left hi) he hp)⟩

section Physical
variable {D I : Type} [DecidableEq D] {F A : Finset I} {s : I → Mask D} {R : Finset D}
    {r : I} {Y : Ends X ↥A} {a : ↥A} {B : Submodule Bit (Mask D)} {U : Finset (Mask D)}

def requests (R : Finset D) (U : Finset (Mask D)) (x : Mask D) :=
  ∃ i ∈ U,clip R i=x

theorem View.one_side (q : View F s R r A Y a)
    (hf : faithful (clip R) (rows id (insert (s r) U)))
    (hu : ∀ i ∈ U,∀ j ∈ U,i+j ≠ s r) :
    OneSide (labels R s A) a B (requests R U) := by
  rintro i j _ he ⟨u,h₁,hu'⟩ ⟨t,h₂,ht'⟩
  let L := rows id (insert (s r) U)
  have ha : u ∈ L := row_mem id (mem_insert_of_mem h₁)
  have hb : t ∈ L := row_mem id (mem_insert_of_mem h₂)
  have hc : s r ∈ L := row_mem id (mem_insert_self ..)
  apply hu _ h₁ _ h₂
  apply sub_eq_zero.mp
  apply hf _ (L.sub_mem (L.add_mem ha hb) hc)
  rw [map_sub,map_add,hu',ht',he,q.anchor,sub_self]

theorem View.orders (q : View F s R r A Y a)
    (hf : faithful (clip R) (rows id (insert (s r) U)))
    (hu : ∀ i ∈ U,∀ j ∈ U,i+j ≠ s r) :
    ∃ p : Selection Y a,Orders Y (labels R s A) a B (requests R U) p :=
  q.code.orders (q.one_side hf hu)

end Physical
end
end R65.Rate.Graph
