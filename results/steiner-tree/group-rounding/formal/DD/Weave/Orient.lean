import DD.Weave.Start
import DD.Weave.Next
import DD.Weave.Reverse

namespace DD.Weave
open Early Price KSum Budget Twig Tile Tile.Kind
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι} {c : Site V}
   {t : BTree V} {w : ℝ} {z : V}

def innerNote (t : BTree V) (k : Note) := if Late.inner t then k else zero

namespace Wire
variable (r : Wire A c z t w)
include r

theorem twoNotes (p : ℝ) (k : Note) (l : Legal A p t w (mate c) k) :
    Legal A p c.i c.a c.right (innerNote c.i k) ∧
    Legal A p c.j c.b c.left (innerNote c.j k) ∧
    payday A p c (innerNote c.i k) (innerNote c.j k) =
      transfer A p t w (mate c) k + m*mate c := by
  have inn := r.inner
  have h : innerNote t k = k := ite_eq_left ((Late.inner_iff _).mpr inn)
  have u : innerNote (.tip z) k = zero := rfl
  have tmp (w x) : transfer A p (.tip z) w x zero = m*w := rfl
  unfold payday
  rcases r.lone with ⟨e,g,d⟩|⟨e,g,d⟩
  · have a : immediate c.tree := by
      rw [Site.tree,e,g];cases t <;> first | exact False.elim inn | rfl
    have eq : mate c = c.left := ite_eq_left a
    have y : c.left = c.a := by simp [Site.left,e,BTree.near]
    rw [eq] at l ⊢
    rw [e,g,d,h,u,tmp]
    exact ⟨zero_ok ..,l,by rw [add_comm,y]⟩
  · have a : ¬immediate c.tree := by
      rw [Site.tree,e,g];cases t <;> first | exact False.elim inn | exact Bool.false_ne_true
    have eq : mate c = c.right := ite_eq_right a
    have y : c.right = c.b := by simp [Site.right,e,BTree.near]
    rw [eq] at l ⊢
    rw [e,g,d,h,u,tmp]
    exact ⟨l,zero_ok ..,by rw [y]⟩

theorem spending (p : ℝ) (n : Note) :
    let a := unaryCase A p c t w n
    let b := ray c t w n
    let k := descend a t w (mate c)
    m*b.x + (mate c-c.left)/20 + bulkLoss (tag A p t) k t w (mate c) ≤
      ((c.nominal 0).bare-b.bare) + (s-Imax)*(mate c-c.left) + m*mate c := by
  intro a b k
  have ex : (c.nominal 0).bare = b.bare + Price.L*(mate c-c.left) := (r.expose p n).2
  have loss := (cash_high (k:=tag A p t) t k w (mate c)).2.trans (mul_le_mul_of_nonneg_left
    (max_le (sub_nonneg.mpr r.shape.1) (sub_le_sub_left r.close _)) (by norm_num [Price.turn']))
  have pos : (0:ℝ) ≤ Price.L+m+s-Imax-Price.turn'-1/20 := by
    norm_num [Price.m,Price.L,Price.h,s,Imax,Price.turn']
  have x1 : b.x = c.left := rfl
  rw [x1]
  linarith only [ex,loss,mul_nonneg pos (sub_nonneg.mpr r.shape.1)]

end Wire
end
end DD.Weave
