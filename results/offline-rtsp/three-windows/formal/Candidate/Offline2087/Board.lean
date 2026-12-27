import Candidate.Offline2087.Discount

/-! Use the same input occurrence in all three columns. The columns may
change their core, but neither the endpoints nor the final deletion mask. -/
namespace Offline2087.Offer
open OnlineRTSP OnlineRTSP.Network Price Payment

structure Board (V A : Type) where
  edges : List A
  arc : A → Edge V
  label : A → Nat
  start : A → Nat
  depths : A → Vector3
  endpoints : V → Column
  root : V → Bool
  laws : Nat → Law

namespace Board
variable {V A : Type} (b : Board V A)
def data (j : Nat) (take : A → Bool) : ColumnData V A where
  es := b.edges
  ends := b.arc
  keep := take
  late i := decide (j < b.label i)
  Y v := values (b.endpoints v) j
  m i := b.depths i j
  ports := b.root
def slot (j : Nat) (take : A → Bool) (L : Nat → Fund V) : Channel V A :=
  ⟨b.data j take,L j,b.laws j⟩
def sourceArc (pool : List V) (d : Space V) (r : V) (i : A) : Arc where
  cost := fare d (b.arc i)
  X := b.endpoints (b.arc i).2
  Y := b.endpoints (b.arc i).1
  band := b.label i
  first := b.start i
  minor := b.depths i
  law := b.laws
  diff j := (b.data j (fun _ => false)).flowDiff pool d r i
def kept (take : A → Bool) := Payment.edges b.edges b.arc take
def realBill (pool : List V) (d : Space V) (r : V) (take : A → Bool) (i : A) :=
  let x := b.sourceArc pool d r i
  x.minimum + (if take i then x.prize else 0)

structure Sound [DecidableEq V] : Prop where
  order : ∀ v, ordered (b.endpoints v)
  range : ∀ i ∈ b.edges, b.label i ≤ 3
  possible : ∀ i ∈ b.edges, b.start i ≤ b.label i
  late : ∀ j < 3, ∀ mask, (b.data j mask).Descends
  moment : ∀ j < 3, ∀ mask, (b.data j mask).Exact (b.laws j)
  blocked : ∀ i ∈ b.edges, ∀ j < b.start i, b.depths i j=0

variable {b}

theorem aligned (b : Board V A) (j : Nat) (take : A → Bool) (pool : List V)
    (d : Space V) (r : V) (i : A) :
    (b.data j take).budget pool d r (b.laws j) i =
      (b.sourceArc pool d r i).charge j (take i) := by
  have k : (b.data j take).kappa i = (b.sourceArc pool d r i).height j := by
    unfold ColumnData.kappa Arc.height xy
    change max (values (b.endpoints (b.arc i).1) j) (values (b.endpoints (b.arc i).2) j) =
      max (values (b.endpoints (b.arc i).2) j) (values (b.endpoints (b.arc i).1) j)
    grind
  simp only [ColumnData.budget,Arc.charge,k]
  simp only [data,sourceArc,Arc.fuel,decide_eq_true_eq]
  rfl

theorem same_charge (b : Board V A) (pool : List V) (d : Space V) (r : V)
    (take : A → Bool) (L : Nat → Fund V) :
    sumOn (b.kept take) (fare d) +
        Tail.g*((b.slot 0 take L).cost pool d r+(b.slot 1 take L).cost pool d r+
          (b.slot 2 take L).cost pool d r) = sumOn b.edges (b.realBill pool d r take) := by
  simp only [kept,Payment.edges,sum_map,Join.sum_mask,Join.bill,Channel.cost,slot]
  have e (j : Nat) : sumOn (b.data j take).es ((b.data j take).budget pool d r (b.laws j)) =
      sumOn b.edges (fun i => (b.sourceArc pool d r i).charge j (take i)) :=
    sumOn_congr b.edges (fun i _ => aligned ..)
  rw [e,e,e,←sumOn_add,←sumOn_add,←sum_left,←sumOn_add]
  apply sumOn_congr;intro i _
  exact (b.sourceArc pool d r i).recombine (take i)

variable [DecidableEq V] {pool : List V} {d : Space V} {r : V}

theorem sound_arc (h : b.Sound) (full : ∀ v, v ∈ pool) (d : Space V)
    (root : b.root r=true) {i : A} (m : i ∈ b.edges) : (b.sourceArc pool d r i).Valid := by
  let noneTaken := fun _ : A => false
  refine ⟨d.pos ..,⟨h.order _,h.order _⟩,h.range i m,h.possible i m,?_,?_,?_,?_⟩
  · intro j k late
    have a : (b.data j noneTaken).late i=true := decide_eq_true late
    have e := (h.late j k noneTaken).interval i m a
    exact ⟨e.1,e.2,h.blocked i m j⟩
  · intro j k s;exact ColumnData.range_diff (h.late j k noneTaken) full d root i s
  · intro j k t
    exact (h.moment j k noneTaken).2 i m (decide_eq_true t)
  · intro j k _
    have a := (b.data j noneTaken).cap_delta pool d r i (h.moment j k noneTaken)
    have eq : (b.data j noneTaken).kappa i = (b.sourceArc pool d r i).height j := by
      unfold ColumnData.kappa Arc.height xy
      simp only [sourceArc,data];grind
    rw [eq] at a;exact a

theorem cost_after_deletions (h : b.Sound) (full : ∀ i, i ∈ pool) (nd : pool.Nodup)
    (take : A → Bool) {F : Fund V} {tree : Graph V} (base : Base b.root F tree r)
    (L : Nat → Fund V) (late : ∀ j<3, Residue b.root (fun v => values (b.endpoints v) j) (L j))
    (limit : price d F ≤ 1)
    (t₀ : price d (L 0) ≤ 1-Tail.t₀) (t₁ : price d (L 1) ≤ 1-Tail.t₁)
    (t₂ : price d (L 2) ≤ 1-Tail.t₂)
    {vs : List V} (vd : vs.Nodup) (loc : Local vs (b.kept take)) :
    let pairing := minimumPairs pool vs r d (b.kept take)
    Pairing (b.kept take) pairing ∧ parity (b.kept take++pairing) r r ∧
    sumOn (b.kept take++pairing) (fare d) ≤
      1/2 - Tail.U + sumOn tree (fare d) + sumOn b.edges (b.realBill pool d r take) := by
  have valid (j : Nat) (k : j<3) : Consistent b.root (b.kept take) (b.slot j take L) :=
    ⟨rfl,rfl,h.late j k take,h.moment j k take,late j k⟩
  obtain ⟨p,q,c⟩ := matching d full nd base (valid 0 (by decide))
    (valid 1 (by decide)) (valid 2 (by decide)) limit t₀ t₁ t₂ vd loc
  refine ⟨p,q,?_⟩
  rw [sum_append,←same_charge _ _ _ _ _ L]
  grind

end Board
end Offline2087.Offer
