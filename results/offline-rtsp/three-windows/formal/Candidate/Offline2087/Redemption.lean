import Candidate.Offline2087.Board

/-! The actual mask in (3) is computed by the three concrete walks.
The total point quota enters once through the inequality of sums. -/
namespace Offline2087.Offer
open OnlineRTSP OnlineRTSP.Network Price Payment

structure Walks (V : Type) where
  first : List V
  second : List V
  third : List V

namespace Walks
open Window
variable {V : Type} [DecidableEq V] (w : Walks V)
def one := after 0 Ticket.direct w.first
def two := after 1 w.one w.second
def hit := after 2 w.two w.third

structure Meets (Y : V → Vector3) (t : List (Ticket V)) : Prop where
  first : meets Y t 0 Ticket.direct w.first
  second : meets Y t 1 w.one w.second
  third : meets Y t 2 w.two w.third

end Walks

namespace Board
variable {V A : Type} (b : Board V A) (pool : List V) (d : Space V)
    (r : V) (outer : V → Bool)

def direct (i : A) := outer (b.arc i).2 && decide (b.start i < 3)
def ticket (i : A) : Window.Ticket V :=
  ⟨(b.arc i).2,b.start i,(b.sourceArc pool d r i).prize,b.direct outer i⟩

def issueList := b.edges.map (b.ticket pool d r outer)
def offer (i : A) :=
  let x := b.sourceArc pool d r i
  x.value (if b.direct outer i then 0 else x.misses)
def total := sumOn b.edges (b.offer pool d r outer)

variable [DecidableEq V] (w : Walks V)
def retain (i : A) := !(w.hit (b.ticket pool d r outer i))

theorem deleted (i : A) : b.retain pool d r outer w i=false ↔
    (outer (b.arc i).2=true ∧ b.start i < 3) ∨
    (b.start i ≤ 0 ∧ (b.arc i).2 ∈ w.first) ∨
    (b.start i ≤ 1 ∧ (b.arc i).2 ∈ w.second) ∨
    (b.start i ≤ 2 ∧ (b.arc i).2 ∈ w.third) := by
  have m := Window.genuine w.first w.second w.third (b.ticket pool d r outer i)
  simp only [ticket,direct,Bool.and_eq_true,decide_eq_true_eq] at m
  change (!(Window.after 2 (Window.after 1 (Window.after 0 Window.Ticket.direct w.first)
    w.second) w.third (b.ticket pool d r outer i)))=false ↔ _
  rw [show ∀ v : Bool, (!v)=false ↔ v=true by intro v;cases v <;> decide]
  exact m

theorem actual_remains (i : A) :
    b.realBill pool d r (b.retain pool d r outer w) i =
    (b.sourceArc pool d r i).minimum+Window.remains w.hit (b.ticket pool d r outer i) := by
  unfold realBill Window.remains retain
  cases h : w.hit (b.ticket pool d r outer i) <;> rfl

omit [DecidableEq V] in
theorem offer_expected (i : A) :
    b.offer pool d r outer i =
      (b.sourceArc pool d r i).minimum+Window.expected (fun v => values (b.endpoints v))
        (b.ticket pool d r outer i) := by
  have aux (k : Bool) (m c t : Rat) :
      m+(if k then 0 else t)*c=m+(if k then 0 else c*t) := by
    cases k <;> grind
  exact aux (b.direct outer i) (b.sourceArc pool d r i).minimum
    (b.sourceArc pool d r i).prize (b.sourceArc pool d r i).misses

theorem once (h : w.Meets (fun v => values (b.endpoints v)) (b.issueList pool d r outer)) :
    sumOn b.edges (b.realBill pool d r (b.retain pool d r outer w)) ≤ b.total pool d r outer := by
  have m := Window.three h.first h.second h.third
  change sumOn (b.issueList pool d r outer) (Window.remains w.hit) ≤ _ at m
  rw [issueList,sum_map,sum_map] at m
  rw [total,sumOn_congr _ (fun i _ => b.actual_remains pool d r outer w i),
    sumOn_congr (f:=b.offer pool d r outer) _ (fun i _ => b.offer_expected pool d r outer i),
    sumOn_add,sumOn_add]
  exact Rat.add_le_add_left.mpr m

variable {b pool d r outer w}

theorem fulfilled (h : b.Sound) (full : ∀ i, i ∈ pool) (nd : pool.Nodup)
    {F : Fund V} {tree : Graph V} (base : Base b.root F tree r)
    (L : Nat → Fund V) (late : ∀ j<3, Residue b.root (fun v => values (b.endpoints v) j) (L j))
    (limit : price d F ≤ 1)
    (t₀ : price d (L 0) ≤ 1-Tail.t₀) (t₁ : price d (L 1) ≤ 1-Tail.t₁)
    (t₂ : price d (L 2) ≤ 1-Tail.t₂)
    (quota : w.Meets (fun v => values (b.endpoints v)) (b.issueList pool d r outer))
    {vs : List V} (vd : vs.Nodup) (loc : Local vs (b.kept (b.retain pool d r outer w))) :
    let G := b.kept (b.retain pool d r outer w)
    let M := minimumPairs pool vs r d G
    Pairing G M ∧ parity (G++M) r r ∧
      sumOn (G++M) (fare d) ≤ 1/2 - Tail.U + sumOn tree (fare d) + b.total pool d r outer := by
  obtain ⟨u,v,c⟩ := cost_after_deletions h full nd _ base L late limit t₀ t₁ t₂ vd loc
  exact ⟨u,v,Rat.le_trans c (Rat.add_le_add_left.mpr (once _ _ _ _ _ _ quota))⟩

end Board
end Offline2087.Offer
