import RealT4.Anchors

/-! Row-major order is used for selecting a point. The search invariant tracks
positions. With duplicate values every occurrence remains. -/
namespace RealT4.Board
abbrev Bounds (E : Type) := Pt × E × E
abbrev Probe (E : Type) := Bounds E × ℕ

def ordinal (d : ℕ) (p : Pt) := p.1*d+p.2
def locate (d j : ℕ) : Pt := (j/d,j%d)

theorem toOrdinal {p : Pt} {d : ℕ} (h : fine d p) : ordinal d p < d*d := by
  have hm := Nat.mul_le_mul_right d h.1
  rw [Nat.succ_mul] at hm
  unfold ordinal
  have := h.2
  omega
theorem ordinalRound {p : Pt} {d : ℕ} (h : fine d p) : locate d (ordinal d p) = p := by
  unfold ordinal locate
  have hd := (Nat.zero_le _).trans_lt h.2
  rw [Nat.mul_comm p.1 d,Nat.mul_add_div hd,Nat.div_eq_of_lt h.2,
    Nat.mul_add_mod,Nat.mod_eq_of_lt h.2]
  simp
theorem locateRound (d j : ℕ) : ordinal d (locate d j) = j := by
  change j/d*d+j%d=j
  rw [mul_comm, Nat.div_add_mod]
theorem inSquare {d j : ℕ} (hj : j < d*d) : fine d (locate d j) := by
  have h : 0 < d := by by_contra he; rw [show d=0 by omega] at hj;omega
  exact ⟨(Nat.div_lt_iff_lt_mul h).mpr hj,Nat.mod_lt _ h⟩

theorem ordinal_lt {d j : ℕ} {p : Pt} (h : fine d p) :
    ordinal d p < j ↔ p.1 < j/d ∨ (p.1 = j/d ∧ p.2 < j%d) := by
  have hp := h.2
  have hd := (Nat.zero_le _).trans_lt hp
  have hm : j/d*d+j%d=j := by rw [mul_comm, Nat.div_add_mod]
  have := Nat.mod_lt j hd
  unfold ordinal
  rcases lt_trichotomy p.1 (j/d) with he|he|he
  · have := Nat.mul_le_mul_right d he
    rw [Nat.succ_mul] at this
    omega
  · rw [he];omega
  · have := Nat.mul_le_mul_right d he
    rw [Nat.succ_mul] at this
    omega

end RealT4.Board

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Board
variable {I X A Q : Type} [Fmt X] [Fmt A] [Fmt Q] {C : Context I X} {g : I → Grid}

def View.quot (v : View C g) (j : Field C Q ℕ) : Field C Q ℕ where
  val i q := j.val i q / Board.side (g i)
  cpu D r ht env _ x :=
    (j.cpu D r ht env x).div (Eval.unitUse (C:=C) v.api D r ht env).left.right
def View.rem (v : View C g) (j : Field C Q ℕ) : Field C Q ℕ where
  val i q := j.val i q % Board.side (g i)
  cpu D r ht env _ x :=
    (j.cpu D r ht env x).mod (Eval.unitUse (C:=C) v.api D r ht env).left.right

def View.wide (v : View C g) : Width C := Width.publicSize C v.d.bounded.k

theorem View.side_lt (v : View C g) (i : I) : Board.side (g i) < 2^v.wide.n i :=
  ((v.d.bounded.le i).trans (words_mono _ (Nat.le_add_right _ 2))).trans_lt
    (addr_spec _ _).full

def Device.prefix (v : Device C g) (f : Field C A ℕ) (n : Field C Q ℕ) :
    Form C A A Q :=
  (Form.ltAQ v.wide f A (v.quot n)).plus
    ((Form.matchL A f (v.quot n)).times (Form.ltBQ v.wide A f (v.rem n)))

theorem Device.prefix_val (v : Device C g) (f : Field C A ℕ) (n : Field C Q ℕ)
    (i : I) (x y : A) (q : Q)
    (hf : fine (Board.side (g i)) (f.val i x,f.val i y))
    (hn : n.val i q ≤ Board.side (g i)*Board.side (g i)) :
    (v.prefix f n).value i x y q =
      if ordinal (Board.side (g i)) (f.val i x,f.val i y)<n.val i q then 1 else 0 := by
  have h₁ : (v.quot n).val i q < 2^v.wide.n i := by
    have he := (Nat.div_le_div_right (c:=Board.side (g i)) hn)
    rw [Nat.mul_div_cancel _ (v.dp i)] at he
    exact he.trans_lt (v.side_lt i)
  have h₂ : (v.rem n).val i q < 2^v.wide.n i :=
    (Nat.mod_lt (n.val i q) (v.dp i)).trans (v.side_lt i)
  rw [Device.prefix,Form.plus_val,Form.times_val,Form.matchL_val,
    Form.ltAQ_val _ _ _ _ _ _ _ h₁,Form.ltBQ_val _ _ _ _ _ _ _ h₂]
  simp only [View.quot,View.rem,ordinal_lt hf]
  split_ifs <;> grind

end RealT4.Circuit
