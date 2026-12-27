import Candidate.Offline2087.ReturnProof
namespace Offline2087.Recovery
open OnlineRTSP OnlineRTSP.Network Offer Color Channel Island Quota

variable {C V : Type} [DecidableEq C] [DecidableEq V]
    {r : Recovery C V} {i j : C} {q : Color.Fraction C V} {T : Rat} {B : Nat}
    {x y : V} {g : Graph V}

def witness (r : Recovery C V) (w : C → List V) (s : V → C) : Fraction C V :=
  ⟨fun i x => if x=r.home then 0 else if s x=i then 1 else 0,
   fun i => Color.count (Paint.closed r.home (w i))⟩

structure Tours (r : Recovery C V) (w : C → List V) (s : V → C) (B : Nat) : Prop where
  length : ∀ i, (w i).length+1 ≤ B
  serves : ∀ x, r.eligible (s x) x=true
  seen : ∀ x, x ∈ r.home::w (s x)

variable {w : C → List V} {s : V → C}

omit [DecidableEq C] in
theorem balance_trail (v : V) {x y : V} (t : Trail x g y) :
    sumOn g (Split.priceTo v)=bit (decide (y=v))-bit (decide (x=v)) := by
  induction t with
  | nil => change (0:Rat)=_;grind
  | @step a b c l _ ih =>
    change bit (decide (b=v))-bit (decide (a=v))+sumOn l (Split.priceTo v)=_
    rw [ih];grind

omit [DecidableEq C] [DecidableEq V] in
theorem closes (x : V) (l : List V) : Trail x (Paint.closed x l) x := by
  have t := trail_moves x (l++[x])
  rw [endpoint_join,show endpoint (endpoint x l) [x]=x by rfl] at t;exact t

omit [DecidableEq C] in
theorem conserves {vs : List V} (full : ∀ v, v ∈ vs) (nd : vs.Nodup) (x : V) (l : List V) :
    Split.Conserves vs (Color.count (Paint.closed x l)) := by
  intro v
  change pay (Network.complete vs) _ (Split.priceTo v)=0
  rw [Color.recount full nd,balance_trail v (closes ..)];grind

omit [DecidableEq C] in
theorem count_le (l : Graph V) (e : Edge V) : Color.count l e ≤ (l.length:Rat) := by
  have k := sumOn_constant l 1
  rw [Rat.mul_one] at k
  rw [←k];apply sumOn_mono;intro t _;split <;> grind

omit [DecidableEq C] in
theorem same_cut {vs : List V} (full : ∀ v, v ∈ vs) (nd : vs.Nodup) (l : Graph V)
    (S : V → Bool) :
    boundary (Network.complete vs) (Color.count l) S=boundary l (fun _ => 1) S := by
  let f := fun e : Edge V => edgeCut S e 1
  have t : boundary (Network.complete vs) (Color.count l) S =
      pay (Network.complete vs) (Color.count l) f := by
    apply sumOn_congr;intro e _;unfold f edgeCut;split <;> grind
  rw [t,Color.recount full nd];rfl

theorem Valid.implement (h : r.Valid) (t : r.Tours w s B)
    (b : sumOn r.axis.labels (fun i => sumOn (Paint.closed r.home (w i)) (r.fee i))≤T) :
    r.sys.Directed r.fee T B (r.witness w s) := by
  refine ⟨?_,?_,?_,?_,?_,fun i => conserves h.full h.clean r.home (w i),?_⟩
  · intro i v
    have e : r.sys.eligible (s v) v=true := t.serves v
    simp only [witness,System.bound]
    split <;> grind
  · intro v
    by_cases z : v=r.home
    · simp only [witness,System.want,sys,z,List.mem_singleton,ite_true,all_zero]
    · simp only [witness,System.want,sys,List.mem_singleton,ite_eq_right z]
      exact Payment.sum_one h.time.clean (h.time.full _) (fun _ => 1)
  · intro i e
    refine ⟨Color.count_nn ..,Rat.le_trans (count_le _ _) (Rat.natCast_le_natCast.mpr ?_)⟩
    rw [Paint.closed,moves_length,List.length_append,List.length_singleton]
    exact t.length i
  · intro i
    change pay (Network.complete r.vs) (Color.count (Paint.closed r.home (w i))) (fun _ => 0) ≤ 0
    rw [Color.recount h.full h.clean,all_zero];exact Rat.le_refl
  · intro i S avoid v hit
    have a : S r.home=false := avoid _ (.head _)
    have ne : v≠r.home := by grind
    change 2*(if v=r.home then 0 else if s v=i then 1 else 0) ≤
      boundary (Network.complete r.vs) (Color.count (Paint.closed r.home (w i))) S
    rw [same_cut h.full h.clean,ite_eq_right ne]
    have u := cut_changes S r.home (w i++[r.home])
    by_cases e : s v=i
    · have q := t.seen v
      rw [e] at q
      rw [ite_eq_left e,Rat.mul_one]
      apply u.2.2
      · exact ⟨v,List.mem_append_left [r.home] q,by grind⟩
      · rw [endpoint_join];rfl
    · rw [ite_eq_right e,Rat.mul_zero];exact u.1
  · apply Rat.le_trans _ b
    apply sumOn_mono;intro i _
    change pay (Network.complete r.vs) (Color.count _) _ ≤ _
    rw [Color.recount h.full h.clean];exact Rat.le_refl

end Offline2087.Recovery
