import Candidate.Offline2087.GraftCode

namespace Offline2087.Split
open OnlineRTSP OnlineRTSP.Network Distribution

variable {V A : Type} [DecidableEq V] {B : Roots A V} {l m L : Rows A V} {D : Nat}
    {p u : V} {z : Cap V} {b : Rat} {vs : List V}

structure Kept (B : Roots A V) (L : Rows A V) (D : Nat) (l : Rows A V) : Prop where
  live : normalized l
  ticks : fine D l
  past : ∀ x ∈ l, ∃ y ∈ L, x.1.1=y.1.1
  order : ∀ x ∈ l, Branch (B x.1.1) x.1.2

theorem RowsOK.kept (h : RowsOK B z l) (ticks : fine D l) :
    Kept B l D l := ⟨h.norm,ticks,fun _ m => ⟨_,m,rfl⟩,h.rooted⟩

theorem Kept.raised (h : Kept B L D l) (sel : Entry A V → Bool)
    (f : Entry A V → Entry A V) (q : Rat) (price : IntegralAt D q)
    (current : ∀ x, (f x).1=x.1)
    (safe : ∀ x ∈ l, sel x.1=true → Branch (B (f x.1).1) (f x.1).2) :
    Kept B L D (fill sel f q l) := by
  refine ⟨normalized_fill _ _ h.live,fine_fill _ _ _ _ h.ticks price,?_,?_⟩
  · intro x m
    obtain ⟨a,u,k⟩ := rows _ _ _ _ x m
    obtain ⟨v,w,t⟩ := h.past _ u
    refine ⟨_,w,?_⟩
    rcases k with z|⟨_,z⟩
    · rw [z,t]
    · rw [z,current,t]
  · intro x m
    obtain ⟨a,u,k⟩ := rows _ _ _ _ x m
    rcases k with z|⟨g,z⟩
    · rw [z];exact h.order _ u
    · rw [z];exact safe _ u g

theorem Kept.edited (h : Kept B L D l) (p : V) (x : List (Edge V × Rat))
    (steps : ∀ a ∈ x, IntegralAt D a.2) : Kept B L D (applyEdits B p l x) := by
  induction x generalizing l with
  | nil => exact h
  | cons e x ih =>
    have w : Kept B L D (lift B p e l) :=
      h.raised (has e.1) (replace B p e.1) e.2 (steps _ (.head _))
        (fun _ => rfl) (fun _ _ _ => (graft_spec ..).1)
    exact ih w (fun a m => steps a (.tail _ m))

theorem Kept.leaves (h : Kept B L D l) (p : V) (vs : List V) (f : lattice D z)
    (q : IntegralAt D b) : Kept B L D (Split.leaves B b z p l vs) := by
  induction vs generalizing l with
  | nil => exact h
  | cons x vs ih =>
    have w : Kept B L D (addLeaf B b z p l x) :=
      h.raised (fits B p x) (attach p x) _ (room_grid B _ _ h.ticks f q) (fun _ => rfl)
        (fun a m t => .grow (h.order _ m) ((fits_iff ..).mp t).1 ((fits_iff ..).mp t).2)
    exact ih w

theorem branch_length {g : Graph V} {r : Quota.Side V} (h : Branch r g) (all : ∀ v, v ∈ vs) :
    g.length ≤ vs.length := by
  have a := Quota.sum_subset (w:=fun _ => 1) h.unique
    (show (g.map Prod.snd) ⊆ vs from fun _ _ => all _) (fun _ _ => by grind)
  rw [sumOn_constant,sumOn_constant,Rat.mul_one,Rat.mul_one,List.length_map] at a
  exact Rat.natCast_le_natCast.mp a

variable [Bit.Codec V] [Bit.Codec A]
def rowCap (origin big maxRows n d : Nat) :=
  tableCap (origin+((big+1)*n+1)+1) maxRows d

theorem Kept.bound (h : Kept B L D l) (pd : 0<D) (full : ∀ v, v ∈ vs) {k : Nat}
    (n : l.length ≤ k) : Bit.width l ≤
      rowCap (Bit.width L) (Bit.width (Network.complete vs)) k vs.length (digits D) := by
  refine rows_limit pd h.live.1 (by rw [h.live.2];exact Rat.le_refl) h.ticks ?_ n
  intro x m
  obtain ⟨y,old,same⟩ := h.past _ m
  have a := Bit.width_mem old
  change Bit.width (y.1,y.2) ≤ Bit.width L at a
  rw [Bit.width_pair,Bit.width_pair] at a
  have b := Bit.width_list (l:=x.1.2) (fun e _ => Bit.width_mem (Stored.all_edges vs full e))
  have q := Nat.mul_le_mul_left (Bit.width (Network.complete vs)+1)
    (branch_length (h.order _ m) full)
  change Bit.width (x.1.1,x.1.2) ≤ _
  rw [Bit.width_pair,same]
  change Bit.width y.1.1 + Bit.width y.1.2 + 1 + Bit.width y.2 + 1 ≤ Bit.width L at a
  have b₁ : Bit.width y.1.1 ≤ Bit.width L := by omega
  exact Nat.add_le_add (Nat.add_le_add b₁ (by omega)) (Nat.le_refl _)

end Offline2087.Split
