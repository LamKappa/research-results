import DD.Weave.Delay
import DD.Weave.Note
import DD.Tile.Range
namespace DD.Weave
open KSum Price Twig Early Budget Finset Tile Tile.Kind
noncomputable section
variable {V ι : Type} [DecidableEq V] (A : World V ι) (p : ℝ) (c : Site V) (n : Note)

def projected : Geo := c.nominal (n.angle*(c.left+c.z))
def category : Role := ⟨tag A p c.i,tag A p c.j,tag A p c.tree,n.state⟩

def together (b : Geo) : Prop :=
    6*(b.w-b.W) ≤ b.x ∧ 6*(b.W-b.w) ≤ b.x ∧ 6*b.g ≤ b.x
instance (b : Geo) : Decidable (together b) := by unfold together;infer_instance

def chooseDirection (a : Role) (b : Geo) :=
  if a.dual ∧ together b then 2 else
    if (Job.mk a 0 false 0 0).pivot b ≤ 0 then 0 else 1

def clause (a : Role) (b : Geo) (l r : ℕ) : Job :=
  let q := chooseDirection a b
  let third := a.handler q && decide ((Job.mk a q false 0 0).tgt b ≤ 2*Job.clip b)
  let typed := q == 2 && a.lo
  ⟨a,q,third,if typed then l else 0,if typed then r else 0⟩

def splitJob := clause (category A p c n) (projected c n) (backlogOf c.i) (backlogOf c.j)

structure Twins (A : World V ι) (c : Site V) : Prop where
  head : c.OK A
  i : Inner c.i
  j : Inner c.j

theorem clause_bounds (a : Role) (b : Geo) (i j : ℕ) :
    let t := clause a b i j
    t.way < a.coord ∧
    (¬t.typed → t.left = 0 ∧ t.right = 0 ∧ (t.special → t.handler t.way)) := by
  intro t
  constructor
  · change chooseDirection a b < a.coord
    by_cases e : a.dual
    · simp only [Role.coord,e,ite_true,chooseDirection];split_ifs <;> decide
    · rw [Role.coord,ite_eq_right e,chooseDirection,ite_eq_right (fun q => e q.1)]
      split <;> decide
  · have e : t.left = (if t.typed then i else 0) := rfl
    have f : t.right = (if t.typed then j else 0) := rfl
    intro k
    rw [e,f,ite_eq_right k,ite_eq_right k]
    exact ⟨rfl,rfl,fun h => ((Bool.and_eq_true ..).mp h).1⟩

theorem typed_bounds (a : Role) (b : Geo) {i j : ℕ} (hi : i < 4) (hj : j < 4) :
    let t := clause a b i j
    t.typed → t.left < 4 ∧ t.right < 4 ∧ t.special = false := by
  intro t k
  have e : t.left = (if t.typed then i else 0) := rfl
  have f : t.right = (if t.typed then j else 0) := rfl
  have d : t.way = 2 := beq_iff_eq.mp ((Bool.and_eq_true ..).mp k).1
  rw [e,f,ite_eq_left k,ite_eq_left k]
  have z : t.handler t.way = false := by simp [d,Role.handler,Role.nearC]
  exact ⟨hi,hj,by change (t.handler t.way && _) = false;rw [z];rfl⟩

variable {A p c n} {L : ℝ}
namespace Twins
variable (h : Twins A c)
include h
theorem first : Late.inner c.i := (Late.inner_iff _).mpr h.i
theorem second : Late.inner c.j := (Late.inner_iff _).mpr h.j
theorem noinfo : info c.tree = none := by
  have i := h.i
  have j := h.j
  rw [Site.tree]
  cases q : c.i with
  | tip => rw [q] at i;exact False.elim i
  | fork =>
    cases s : c.j with
    | tip => rw [s] at j;exact False.elim j
    | fork => rfl

theorem not_cherry : ¬Late.cherry c.tree := by
  have i := h.i
  rw [Site.tree]
  cases p : c.i with
  | tip => rw [p] at i;exact False.elim i
  | fork => exact Bool.false_ne_true

theorem nonearly : ¬immediate c.tree := by
  have i := h.i
  rw [Site.tree]
  cases p : c.i with
  | tip => rw [p] at i;exact False.elim i
  | fork => exact Bool.false_ne_true

theorem legal (e : Legal A p c.tree c.w L n) : Layout (splitJob A p c n) := by
  let a := category A p c n
  have u : ¬a.unary := fun f => tag_inner _ _ h.i (beq_iff_eq.mp f)
  have qs : a.ty = N ∨ a.ty = Z := by
    change tag A p c.tree = N ∨ tag A p c.tree = Z
    rw [major_tag _ _ (show Inner c.tree from trivial) h.not_cherry]
    split <;> simp
  have early (k : a.ty = N) : p ≤ A.slice c.tree := by
    change tag A p c.tree = N at k
    rw [major_tag _ _ (show Inner c.tree from trivial) h.not_cherry] at k
    split at k;assumption;contradiction
  have d : ¬a.delay := by
    obtain ⟨_,_,l,m,b,_⟩ := e
    have i : backlogOf c.tree = 3 := by rw [backlogOf,h.noinfo]
    change ¬ (token (tag A p c.tree) n).delay
    rw [Role.delay];simp only [Bool.or_eq_true]
    rintro ((x|x)|x)
    · exact (by have := l x;omega)
    · exact (by have := m x;omega)
    · exact (by have := b x;omega)
  have ch := clause_bounds a (projected c n) (backlogOf c.i) (backlogOf c.j)
  exact ⟨tag_inner _ _ h.j,qs,
    fun k => ⟨child_below h.head.part.left (by rw [Site.tree,labels_fork];exact subset_union_left)
        (early k),child_below h.head.part.right
          (by rw [Site.tree,labels_fork];exact subset_union_right) (early k)⟩,
    e.within.1,fun t => (d t).elim,fun t => (u t).elim,fun _ => ch.1,
    fun _ => typed_bounds a (projected c n) (backlog_range c.i) (backlog_range c.j),fun _ => ch.2⟩
end Twins
end
end DD.Weave
