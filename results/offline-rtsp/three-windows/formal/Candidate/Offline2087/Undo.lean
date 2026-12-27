import Candidate.Offline2087.Inflow
import Candidate.Offline2087.ArcSize

namespace Offline2087.Split
open OnlineRTSP OnlineRTSP.Network Distribution
variable {V A : Type} [DecidableEq V]
    {B : Roots A V} {l m : Rows A V} {z : Cap V} {p o : V} {vs : List V}
    {r : V → Rat} {b : Rat} {D : Nat}

def applyEdits (B : Roots A V) (p : V) (l : Rows A V) (a : List (Edge V × Rat)) :=
  a.foldl (fun t e => lift B p e t) l
def undo (vs : List V) (o : V) (B : Roots A V) (r : V → Rat) (p : V)
    (z : Cap V) (l : Rows A V) (es : Graph V) :=
  applyEdits B p l (edits vs o r p z es)

theorem undo_spec (v : Valid vs o z r) (p : V) (es : Graph V)
    (h : RowsOK B (scan vs o r p z es) l) :
    RowsOK B z (undo vs o B r p z l es) ∧
    Extends B l (undo vs o B r p z l es) := by
  induction es generalizing z with
  | nil => exact ⟨h,Extends.refl ..⟩
  | cons e es ih =>
    have a := safe v p e
    obtain ⟨b,t⟩ := ih (a.preserve v) h
    unfold undo applyEdits
    rw [edits,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact ⟨lift_good v.nn b a,t.trans (lift_grows b p e a.nn)⟩

theorem edits_length (B : Roots A V) (p : V) (l : Rows A V) (a : List (Edge V × Rat)) :
    (applyEdits B p l a).length ≤ l.length+a.length := by
  induction a generalizing l with
  | nil => exact Nat.le_refl _
  | cons t a ih =>
    have q : (lift B p t l).length ≤ l.length+1 := length_fill .. 
    have v := ih (lift B p t l)
    rw [List.length_cons]
    exact Nat.le_trans v (by omega)

theorem applyEdits_fine (B : Roots A V) (p : V) (f : fine D l) (a : List (Edge V × Rat))
    (ticks : ∀ t ∈ a, IntegralAt D t.2) : fine D (applyEdits B p l a) := by
  induction a generalizing l with
  | nil => exact f
  | cons t a ih =>
    have q : fine D (lift B p t l) := fine_fill _ _ _ _ f (ticks _ (.head _))
    exact ih q (fun w m => ticks w (.tail _ m))

theorem room_grid (B : Roots A V) (p u : V) (f : fine D l) (x : lattice D z)
    (t : IntegralAt D b) : IntegralAt D (room B b z p u l) :=
  ((x (u,p)).sub (mass_fine f _)).min
    ((IntegralAt.zero D).max (t.sub (mass_fine f _)))

theorem leaves_fine (B : Roots A V) (p : V) (f : fine D l) (x : lattice D z)
    (t : IntegralAt D b) (vs : List V) : fine D (leaves B b z p l vs) := by
  induction vs generalizing l with
  | nil => exact f
  | cons u vs ih =>
    have w : fine D (addLeaf B b z p l u) :=
      fine_fill _ _ _ _ f (room_grid B p u f x t)
    exact ih w

theorem leaves_length (B : Roots A V) (p : V) (l : Rows A V) (b : Rat)
    (z : Cap V) (vs : List V) :
    (leaves B b z p l vs).length ≤ l.length+vs.length := by
  induction vs generalizing l with
  | nil => exact Nat.le_refl _
  | cons u vs ih =>
    have t : (addLeaf B b z p l u).length ≤ l.length+1 := length_fill ..
    have v := ih (addLeaf B b z p l u)
    rw [List.length_cons];exact Nat.le_trans v (by omega)

def restore (vs : List V) (o : V) (B : Roots A V) (r : V → Rat) (p : V)
    (z : Cap V) (l : Rows A V) (b : Rat) :=
  leaves B b z p (undo vs o B r p z l (Network.complete vs)) vs

theorem restore_spec (v : Valid vs o z r) (p : V)
    (h : RowsOK B (eliminate vs o r p z) l) (b : Rat) :
    RowsOK B z (restore vs o B r p z l b) ∧ Extends B l (restore vs o B r p z l b) := by
  obtain ⟨k,q⟩ := undo_spec v p (Network.complete vs) h
  obtain ⟨a,u,_⟩ := leaves_ok k p b vs
  exact ⟨a,q.trans u⟩

theorem restore_length (vs : List V) (o : V) (B : Roots A V) (r : V → Rat) (p : V)
    (z : Cap V) (l : Rows A V) (b : Rat) :
    (restore vs o B r p z l b).length ≤ l.length+(Network.complete vs).length+vs.length := by
  have q := edits_length B p l (edits vs o r p z (Network.complete vs))
  rw [edit_size] at q
  exact Nat.le_trans (leaves_length ..) (Nat.add_le_add q (Nat.le_refl _))

theorem restore_fine (v : Valid vs o z r) (p : V) (B : Roots A V) (f : fine D l)
    (x : lattice D z) (a : ∀ w, IntegralAt D (r w)) (t : IntegralAt D b) :
    fine D (restore vs o B r p z l b) :=
  leaves_fine B p (applyEdits_fine B p f _
    (fun e m => (edit_width v x a p _ e m).1)) x t vs

end Offline2087.Split
