import DD.Bounds
/-! Keep the finite sentinel explicit. An unavailable closed state
must not be used to dominate an actual open solution. -/
namespace DD.Reduce
open KSum Finset
noncomputable section

def Pay (R x y d : ℝ) := y < R → x ≤ y+d
variable {R x y z w b d : ℝ}

theorem Pay.le (a : x ≤ y+d) : Pay R x y d := fun _ => a
theorem Pay.min {x' y' : ℝ} (a : Pay R x y d) (b : Pay R x' y' d) :
    Pay R (min x x') (min y y') d := by
  rcases le_total y y' with h|h
  · rw [min_eq_left h]; exact fun m => (min_le_left ..).trans (a m)
  · rw [min_eq_right h]; exact fun m => (min_le_right ..).trans (b m)

theorem Pay.plus (a : Pay R x y d) (w0 : 0 ≤ w) : Pay R (x+w) (y+w) d := by
  intro h
  linarith [a (by linarith)]

theorem Pay.before (a : Pay R x y d) (w0 : 0 ≤ w) : Pay R (w+x) (w+y) d := by
  rw [add_comm w x,add_comm w y]
  exact a.plus w0

structure Discount (R : ℝ) (p q : Port) (d : ℝ) : Prop where
  o : Pay R p.o q.o d
  c : Pay R p.c q.c d
  s : Pay R p.s q.s d

variable {p q u : Port}
theorem Discount.edge (h : Discount R p q d) (nw : 0 ≤ w) :
    Discount R (p.edge w) (q.edge w) d :=
  ⟨h.c.min (h.o.plus nw),h.c,h.s.plus nw⟩

theorem Discount.join (h : Discount R p q d) (other : u.lawful) :
    Discount R (p.join u) (q.join u) d := by
  have e : Pay R (p.join u).s (q.join u).s d :=
    (h.s.plus other.1).min (h.o.plus other.s0)
  exact ⟨h.o.plus other.1,(h.c.plus other.c0).min e,e⟩

theorem Discount.join' (h : Discount R p q d) (other : u.lawful) :
    Discount R (u.join p) (u.join q) d := by
  rw [Port.join_comm u p, Port.join_comm u q]
  exact h.join other

def out (p : Port) (b : ℝ) := min p.c (p.o+b)

theorem Discount.final (h : Discount R p q d) (nb : 0 ≤ b) (small : out q b < R) :
    out p b ≤ out q b + d :=
  (h.c.min (h.o.plus nb)) small

theorem out_nn (h : p.lawful) (nb : 0 ≤ b) : 0 ≤ out p b :=
  le_min h.c0 (add_nonneg h.1 nb)

theorem out_open (h : p.lawful) : out p 0 = p.o := by
  rw [out,add_zero,min_eq_right h.2.1]

theorem out_sandwich (h : p.lawful) (nb : 0 ≤ b) : p.o ≤ out p b :=
  le_min h.2.1 (le_add_of_nonneg_right nb)

variable {V : Type} [DecidableEq V]

def fee (U : Finset V) (v : V) (b : ℝ) := if v ∈ U then 0 else b
def due (R : ℝ) (t : BTree V) (w : ℝ) (v : V) (b : ℝ) (U : Finset V) :=
  out ((Twig.table R U t).edge w) (fee U v b)

theorem charge_pos (U : Finset V) (v : V) (nb : 0 ≤ b) : 0 ≤ fee U v b := by
  unfold fee;split <;> linarith

theorem due_le (U : Finset V) (v : V) (t : BTree V) (R w : ℝ) (nb : 0 ≤ b) :
    due R t w v b U ≤ t.cost+w+b := by
  apply (min_le_right ..).trans
  exact add_le_add (Twig.ask_le R U t w) (by unfold fee;split <;> linarith)

theorem due_empty {t : BTree V} (v : V) (hr : 0 ≤ R) (ht : t.Nonneg)
    (hw : 0 ≤ w) (hb : 0 ≤ b) : due R t w v b ∅ = 0 := by
  apply le_antisymm _ (out_nn ((Twig.lawful hr ht).edge hw) (charge_pos _ v hb))
  exact (min_le_left ..).trans (Twig.none_missing hr ht (by simp)).le

/-- Splitting below a direct leaf. The detached branch sees it as an
external label and pays its fee only when it is actually marked. -/
theorem split (U : Finset V) (v : V) {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w)
    (large : x+w < R) (good : p.lawful) :
    Discount R ((((Twig.table R U (.tip v)).edge x).join p).edge w)
      ((Twig.table R U (.tip v)).edge (x+w)) (out p (fee U v x)) := by
  have hr : 0 ≤ R := by linarith
  by_cases m : v ∈ U
  · rw [Twig.table,ite_eq_left m,fee,ite_eq_left m,out_open good]
    refine ⟨Pay.le ?_,fun a => (lt_irrefl _ a).elim,fun a => ?_⟩
    · change min _ ((min R (0+x)+p.o)+w) ≤ min R (0+(x+w)) + p.o
      apply (min_le_right ..).trans
      rw [zero_add,zero_add,min_eq_right (by linarith : x ≤ R),min_eq_right large.le]
      linarith
    · change R + (x+w) < R at a
      linarith
  · rw [Twig.table,ite_eq_right m,fee,ite_eq_right m]
    let a : Port := ⟨0,0,0⟩
    have j : ((a.edge x).join p).c ≤ out p x := by
      change min (0+p.c) (min (0+x+p.o) _) ≤ min p.c (p.o+x)
      rw [zero_add,zero_add,add_comm x]
      exact min_le_min le_rfl (min_le_left ..)
    have j' : ((a.edge x).join p).s ≤ x + out p x := by
      apply (min_le_left ..).trans
      exact add_le_add (by simp [Port.edge,a]) (out_sandwich good hx)
    have n : ((a.edge (x+w)).o) = 0 := by simp [a,Port.edge,min_eq_left (add_nonneg hx hw)]
    change Discount R (((a.edge x).join p).edge w) (a.edge (x+w)) (out p x)
    refine ⟨Pay.le ?_,Pay.le ?_,Pay.le ?_⟩
    · rw [n,zero_add]
      exact (min_le_left ..).trans j
    · change _ ≤ 0+out p x;rw [zero_add];exact j
    · change ((a.edge x).join p).s + w ≤ 0+(x+w)+out p x
      linarith
end
end DD.Reduce
