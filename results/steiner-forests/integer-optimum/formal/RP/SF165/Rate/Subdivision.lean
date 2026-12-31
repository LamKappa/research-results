import RP.SF165.Rate.Bisect

namespace R65.Rate

inductive Tree
  | leaf (cell : Cell)
  | split (e : Edge) (left right : Tree)

def Tree.OK (k : Kind) : Tree → Patch → Prop
  | .leaf c,p => c.OK k p
  | .split e l r,p => (e = .line → p 2 = p 1) ∧ l.OK k (e.left p) ∧ r.OK k (e.right p)

structure Enclosure where
  cell : Cell
  weight : W3

def Tree.atWeight : Tree → W3 → Enclosure
  | .leaf c,m => ⟨c,m⟩
  | .split e l r,m =>
    if e.lower m then l.atWeight (e.toL m) else r.atWeight (e.toR m)

variable {k : Kind} {m : W3} {p : Patch} {T : Tree}
theorem Tree.atWeight_ok (h : T.OK k p) (hw : m.Good) :
    (T.atWeight m).weight.Good ∧ ∃ q,
      (T.atWeight m).cell.OK k q ∧ Point.avg (T.atWeight m).weight q = Point.avg m p := by
  induction T generalizing p m with
  | leaf c => exact ⟨hw,p,h,rfl⟩
  | split e l r ih ig =>
    obtain ⟨he,hl,hr⟩ := h
    rw [atWeight]
    split
    next hp =>
      obtain ⟨hm,q,hq,heq⟩ := ih hl (Edge.left_ok hw hp)
      exact ⟨hm,q,hq,heq.trans (Edge.left_eq he m)⟩
    next hp =>
      obtain ⟨hm,q,hq,heq⟩ := ig hr (Edge.right_ok hw hp)
      exact ⟨hm,q,hq,heq.trans (Edge.right_eq he m)⟩

structure Checked (k : Kind) (p : Patch) where
  tree : Tree
  valid : tree.OK k p

def Checked.leaf (c : Cell) (h : c.OK k p) : Checked k p := ⟨.leaf c,h⟩

def Edge.Match (e : Edge) (p q u : Patch) :=
  (e = .line → p 2 = p 1) ∧ ∀ i, e.left p i = q i ∧ e.right p i = u i
instance (e : Edge) (p q u : Patch) : Decidable (e.Match p q u) := by
  unfold Edge.Match; infer_instance

def Checked.join {q u : Patch} (e : Edge) (l : Checked k q) (r : Checked k u)
    (h : e.Match p q u) : Checked k p :=
  ⟨.split e l.tree r.tree, h.1,
    (funext (fun i => (h.2 i).1) : e.left p = q).symm ▸ l.valid,
    (funext (fun i => (h.2 i).2) : e.right p = u).symm ▸ r.valid⟩

end R65.Rate
