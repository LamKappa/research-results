import ST.Propagate
/-! The actual charges reproduce the score, including both first
edges affected by a star. -/
namespace ST.Branch
open KSum
variable {V : Type}

noncomputable def Fund : Branch V → ℝ
  | .leaf _ => 0
  | .node _ m l a r b => l.Fund + r.Fund + Mark.gift (fan l a r b) m

variable [DecidableEq V] {w : World V} {v u : V} {l r t : Branch V} {b : Option V}
    {A : Finset V} {m : Mark} {p q : ℝ} {costs : V → V → ℝ} {k : ℕ}

theorem Entry.raw_on (e : Entry w t u none A) : w.on t.root = A := by
  ext i
  simp [e.fell]

theorem Entry.alt_on (e : Entry w t u (some v) A) : w.on t.root = insert t.root A := by
  ext i
  simp [e.fell,or_comm]

theorem Entry.root_on (e : Entry w t u b A) : (w.on t.root).card = A.card + b.isSome.toNat := by
  cases b with
  | none => rw [e.raw_on];rfl
  | some => rw [e.alt_on,Finset.card_insert_of_notMem e.missing];rfl

theorem Entry.left_load (e : Entry w (node v m l p r q) u b A) (h : A.card=k+b.isSome.toNat) :
    pop w.board w.live l.root = m.leftLoad k := by
  change (w.on l.root).card = _
  rw [e.left.raw_on,e.card_left h]

theorem Entry.right_load (e : Entry w (node v m l p r q) u b A) :
    pop w.board w.live r.root = m.rightHead := by
  change (w.on r.root).card = _
  rw [e.right.root_on]
  cases m <;> simp [divert,Mark.rightHead,Bool.toNat]

theorem Entry.cost (e : Entry w t u b A) (h : A.card=k+b.isSome.toNat) (pr : t.Prices costs) :
    (∑ i ∈ t.edges, H (pop w.board w.live i) * price w.map costs i) =
      t.score k + t.Fund := by
  induction t generalizing u b A k with
  | leaf => simp [edges,score,Fund]
  | node v m l p r q il ir =>
    have x := il e.left (k:=m.leftLoad k) (e.card_left h) pr.2.2.1
    have h0 : ({v} : Finset V).card = m.rightLoad + (divert m l.anchor).isSome.toNat := by
      cases m <;> simp [Mark.rightLoad,divert,Bool.toNat]
    have y := ir e.right h0 pr.2.2.2
    have vl : price w.map costs l.root = p := by rw [price,e.built.left.up,pr.1]
    have vr : price w.map costs r.root = q := by rw [price,e.built.right.up,pr.2.1]
    rw [edges,Finset.sum_union e.fresh.split,names_eq l,names_eq r,
      Finset.sum_insert e.fresh.1.root_out,Finset.sum_insert e.fresh.2.1.root_out,x,y,vl,vr,
      e.left_load h,e.right_load,score,Fund]
    ring
end ST.Branch
