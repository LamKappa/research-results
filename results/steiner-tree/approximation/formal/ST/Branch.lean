import ST.Menu
/-! The preferred child is always written first. A reordering preserves
every source-edge length and both endpoint names. -/
namespace ST
open KSum

inductive Branch (V : Type) where
  | leaf (name : V)
  | node (name : V) (label : Mark) (l : Branch V) (a : ℝ) (r : Branch V) (b : ℝ)

namespace Branch
variable {V : Type}

def root : Branch V → V
  | .leaf v | .node v .. => v

def label : Branch V → Mark
  | .leaf _ => .ordinary
  | .node _ m .. => m

def Fork : Branch V → Prop
  | .leaf _ => False
  | .node .. => True

def Safe (t : Branch V) : Prop := ∀ i j, t.label ≠ .discount i j

def spine : Branch V → List ℝ
  | .leaf _ => []
  | .node _ _ l a _ _ => a :: l.spine

def anchor : Branch V → V
  | .leaf v => v
  | .node _ _ l _ _ _ => l.anchor

def wing (t : Branch V) (p : ℝ) : Wing :=
  match t with
  | .leaf _ => ⟨p,[],[]⟩
  | .node _ _ l a r b => ⟨p,a::l.spine,b::r.spine⟩

def fan (l : Branch V) (a : ℝ) (r : Branch V) (b : ℝ) : Fan :=
  ⟨l.wing a, r.wing b⟩

def clear : Branch V → Prop
  | .leaf _ => True
  | .node _ m l _ _ _ => m=.ordinary ∧ l.clear

def ready : Branch V → Prop
  | .leaf _ => True
  | .node _ m l _ r _ => m=.ordinary ∧ l.clear ∧ r.clear

def allowed (l r : Branch V) : Mark → Prop
  | .ordinary => True
  | .star => l.ready ∧ r.ready ∧ r.Fork
  | .discount i j => l.ready ∧ r.ready ∧ l.Fork ∧ i<4 ∧ j<4

def Legal : Branch V → Prop
  | .leaf _ => True
  | .node _ m l _ r _ => l.Legal ∧ r.Legal ∧ l.Safe ∧ allowed l r m

def Pos : Branch V → Prop
  | .leaf _ => True
  | .node _ _ l a r b => l.Pos ∧ 0 ≤ a ∧ r.Pos ∧ 0 ≤ b

def raw : Branch V → Prop
  | .leaf _ => True
  | .node _ m l _ r _ => m=.ordinary ∧ l.raw ∧ r.raw

inductive Similar : Branch V → Branch V → Prop
  | leaf (v : V) : Similar (.leaf v) (.leaf v)
  | node {v m n l a r b s t} (L : Similar l s) (R : Similar r t) :
      Similar (.node v m l a r b) (.node v n s a t b)
  | swap {v m n l a r b s t} (L : Similar l s) (R : Similar r t) :
      Similar (.node v m l a r b) (.node v n t b s a)

variable {s t u l r : Branch V}

theorem similar (t : Branch V) : Similar t t := by
  induction t with
  | leaf v => exact .leaf v
  | node _ _ _ _ _ _ p q => exact .node p q

theorem Similar.trans (h : Similar s t) (k : Similar t u) : Similar s u := by
  induction h generalizing u with
  | leaf v => exact k
  | node a b f g =>
    cases k with
    | node l r => exact .node (f l) (g r)
    | swap l r => exact .swap (f l) (g r)
  | swap a b f g =>
    cases k with
    | node l r => exact .swap (f r) (g l)
    | swap l r => exact .node (f r) (g l)

theorem Similar.pos (h : Similar s t) (p : s.Pos) : t.Pos := by
  induction h with
  | leaf => exact trivial
  | node a b f g => exact ⟨f p.1,p.2.1,g p.2.2.1,p.2.2.2⟩
  | swap a b f g => exact ⟨g p.2.2.1,p.2.2.2,f p.1,p.2.1⟩

theorem clear.safe (h : t.clear) : t.Safe := by
  intro i j
  cases t with
  | leaf => simp [label]
  | node => rw [label,h.1];simp

theorem ready.clean (h : t.ready) : t.clear := by
  cases t
  · exact trivial
  exact ⟨h.1,h.2.1⟩

theorem Pos.trace (h : t.Pos) : ∀ a∈t.spine,0≤a := by
  induction t with
  | leaf => simp [spine]
  | node _ _ l a r b ih _ =>
    rw [spine]
    intro x hx
    rcases List.mem_cons.mp hx with rfl|k
    · exact h.2.1
    exact ih h.1 x k

theorem Pos.good (h : t.Pos) {a} (ha : 0≤a) : (t.wing a).Good := by
  cases t with
  | leaf => simp [wing,Wing.Good,ha]
  | node =>
    exact ⟨ha,by simpa only [wing,List.forall_mem_cons] using And.intro h.2.1 (Pos.trace h.1),
      by simpa only [wing,List.forall_mem_cons] using And.intro h.2.2.2 (Pos.trace h.2.2.1)⟩

theorem Pos.window {a b : ℝ} (L : l.Pos) (ha : 0≤a) (R : r.Pos) (hb : 0≤b) :
    (fan l a r b).Good := ⟨L.good ha, R.good hb⟩

def flip : Branch V → Branch V
  | .leaf v => .leaf v
  | .node v m l a r b => .node v m r b l a

def turn (t : Branch V) (i : ℕ) := if i=0 then t else t.flip

theorem turn_wing (t : Branch V) (i a) : (t.turn i).wing a = (t.wing a).swap i := by
  unfold turn Wing.swap
  split
  · rfl
  cases t <;> rfl

theorem turn_similar (t : Branch V) (i) : t.Similar (t.turn i) := by
  unfold turn
  split
  · exact similar _
  cases t with
  | leaf => exact similar _
  | node => exact .swap (similar _) (similar _)

theorem ready.turn (h : t.ready) (i) : (t.turn i).ready := by
  unfold Branch.turn
  split
  · exact h
  cases t
  · exact trivial
  exact ⟨h.1,h.2.2,h.2.1⟩

theorem Legal.turn (f : t.Legal) (h : t.ready) (i) : (t.turn i).Legal := by
  unfold Branch.turn
  split
  · exact f
  cases t
  · exact trivial
  rw [flip,h.1]
  exact ⟨f.2.1,f.1,h.2.2.safe,trivial⟩

end Branch

def Mark.leftLoad (m : Mark) (k : ℕ) := if m = .star then k+2 else k+1
def Mark.rightLoad (m : Mark) := if m = .star then 0 else 1
def Mark.rightHead (m : Mark) := if m = .star then 2 else 1

noncomputable def Mark.gift (w : Fan) : Mark → ℝ
  | .discount i j => w.discount i j
  | _ => 0

namespace Branch
variable {V : Type}
noncomputable def score : Branch V → ℕ → ℝ
  | .leaf _,_ => 0
  | .node _ m l a r b,k =>
    score l (m.leftLoad k) + H (m.leftLoad k)*a +
      score r m.rightLoad + H m.rightHead*b - Mark.gift (fan l a r b) m

theorem ordinary_score (v : V) (l a r b k) :
    score (node v .ordinary l a r b) k =
    score l (k+1) + H (k+1)*a + score r 1 + b := by
  norm_num [score,Mark.gift,Mark.leftLoad,Mark.rightLoad,Mark.rightHead,H]

end Branch
end ST
