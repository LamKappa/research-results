import DD.Weave.Path
import DD.Late.Cherry
namespace DD.Weave
open KSum Twig Finset Budget Price Early
noncomputable section
variable {V ι : Type} [DecidableEq V]
def debt (A : World V ι) (c : Site V) (z : V) (t : BTree V) (w : ℝ) :=
  Late.rent A 0 (Late.next t) z t (slide t w c.left)

def spare (A : World V ι) (c : Site V) (z : V) (t : BTree V) (w : ℝ) :=
  if Late.next t = 3 then Late.rent A 1 3 z t (slide t w c.left) else 0

def carryFee (A : World V ι) (t : BTree V) :=
  Late.interference A 3 t.rep {trigger t} * t.near

def delay (c : Site V) (t : BTree V) (w : ℝ) :=
  Late.space t - slide t w c.left

namespace Wire
open Late
variable {A : World V ι} {c : Site V} {z : V} {t : BTree V} {w B Q : ℝ}
variable (h : Wire A c z t w)
include h
theorem debt_pos : 0 ≤ debt A c z t w :=
  (toll_bound _ _ _ _ _ _ h.home).nn

theorem spare_pos : 0 ≤ spare A c z t w := by
  rw [spare];split;exact (toll_bound _ _ _ _ _ _ h.home).nn;exact le_rfl

omit h in
theorem full_budget : debt A c z t w + spare A c z t w = utility A c z t w := by
  rw [debt,spare,utility,dues,bothRent]
  split
  · rename_i e;rw [e]
  · rfl

theorem cap_space : delay c t w ≤ t.near :=
  (sub_le_self _ h.offset).trans (space_bounds h.child.legal).2

theorem floor_space : c.left - w - distance t ≤ delay c t w := by
  rw [delay,space,slide]
  linarith [reduced_le h.length (floorLeaf t w) c.left]

theorem back (B : ℝ) :
    e*max 0 (min B (delay c t w)) ≤
      part A c.tree 2 B + debt A c z t w := by
  have root := (safe_two h.head.part).cut B
  have zero := toll_bound A (Late.next t) 0 z t (slide t w c.left) h.home
  let r := min B (delay c t w)
  have k : width (fun l => e*upto r l) ≤
      width (fun l => Simple.strip (extra A c.tree 2) B l +
        borrow A 0 (Late.next t) z t (slide t w c.left) l) := by
    apply ((Budget.Bound.bar r).scale e_pos.le).compare (root.add zero)
    intro l pl
    rw [upto]
    split
    · rename_i d
      rw [mul_one,Simple.strip,ite_eq_left (d.trans (min_le_left ..))]
      exact h.follows (d.trans (min_le_right ..))
    · rw [mul_zero]
      exact (root.add zero).nonneg pl
  rw [Lin.mul,Budget.length,Lin.add] at k
  exact k

theorem relay2 (b : B ≤ delay c t w) (q : B ≤ Q) :
    e*max 0 B ≤ part A c.tree 3 Q + debt A c z t w := by
  have root := (safe_three h.head.part).cut Q
  have paid := toll_bound A (Late.next t) 0 z t (slide t w c.left) h.home
  have k : width (fun l => e*upto B l) ≤
      width (fun l => Simple.strip (extra A c.tree 3) Q l +
        borrow A 0 (Late.next t) z t (slide t w c.left) l) := by
    apply ((Budget.Bound.bar B).scale e_pos.le).compare (root.add paid)
    intro l pl
    rw [upto]
    split
    · rename_i d
      rw [mul_one,Simple.strip,ite_eq_left (d.trans q)]
      have m := h.follows (d.trans b)
      exact m.trans (add_le_add (more_mono (by decide : 1≤3) (by decide : 2≤3)
        (Subset.refl _) (spots h.head.part l)) le_rfl)
    · rw [mul_zero];exact (root.add paid).nonneg pl
  rw [Lin.mul,Budget.length,Lin.add] at k
  exact k

theorem pair_fee (ch : Late.cherry t) :
    0 ≤ carryFee A t ∧ carryFee A t ≤ A.extra t*t.near/3 := by
  have e := full_cherry h.child ch
  have r := t.near_nonneg h.child.legal
  exact ⟨mul_nonneg e.1 r,(mul_le_mul_of_nonneg_right e.2 r).trans_eq (by ring)⟩
end Wire
end
end DD.Weave
