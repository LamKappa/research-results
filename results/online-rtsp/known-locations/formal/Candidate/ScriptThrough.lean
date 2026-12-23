import Candidate.StageThroughReturn
namespace OnlineRTSP.Bit
open Stack Network Deterministic

theorem take_next {A : Type} (l : List A) (x : A) (p : A → Bool) :
    (l++[x]).takeWhile p =
      if (l.all p && p x) then l.takeWhile p++[x] else l.takeWhile p := by
  induction l with
  | nil => cases e : p x <;> simp [List.takeWhile,e]
  | cons y l ih =>
    cases e : p y <;> cases k : l.all p <;> cases h : p x <;> simp [List.takeWhile,e,k,h,ih]

variable {I : Type} {n : I → Nat} {s : I → Expr}
    {A : I → Type} [∀ i, Codec (A i)] {l : ∀ i, List (A i)} {t : I → Rat}

theorem Calc.partUntil (data : Calc n s l) {p : ∀ i, A i → Bool} (test : Apply n s p) :
    Calc n s (fun i => (l i).takeWhile (p i)) := by
  let F := fun i (u : List (A i)) => (u.all (p i),u.takeWhile (p i))
  have out : Calc n s (fun i => F i (l i)) := by
    have blank : Calc n s (fun i => ([] : List (A i))) := PT.const data.input .tip
    apply data.scan F ((data.code.const true).calc.pair blank)
    · apply ((data.bound.plus (Bounded.const n 4)).reindex Visit.i).le
      intro j;unfold F;rw [width_pair]
      have step : j.prev.Sublist (l j.i) := by rw [j.eq];exact List.sublist_append_left ..
      have w := sub_width ((List.takeWhile_prefix (l:=j.prev) (p:=p j.i)).sublist.trans step)
      have v : width (j.prev.all (p j.i)) ≤ 3 := weight_bit _
      omega
    · intro z x prior ctx
      have current := (test Visit.i (fun j => j.a) ctx x).use
      have open0 := prior.fst.use.and current
      exact (open0.calc.pair (Calc.ifThen open0 (prior.snd.append x.singleton) prior.snd)).same
        (fun i => by simp only [F,List.all_append,List.all_cons,List.all_nil,Bool.and_true,take_next])
  exact out.snd

variable {J : Nat} {P : I → StartCase J} {r : ∀ i, Calendar (P i).n}

def decisionNow (p : StartCase J) (r : Calendar p.n) (t : Rat) :=
  (Drive.throughTime t (p.segment r),
    if (p.trip r).1 ≤ t then some ((p.trip r).1,Stored.save (sites p.n) (p.rest r),p.nextOffer r)
    else none)

theorem StartRead.present (h : StartRead n s P r) (clock : Ready n s t) :
    Calc n s (fun i => decisionNow (P i) (r i) (t i)) := by
  have rep := h.output
  have history := rep.fst.partUntil (p:=fun i v => decide (v.1 ≤ t i))
    (fun ⦃_ _⦄ k _ ctx v => (v.fst.use.ratLe (clock.pull k ctx)).calc)
  have early := rep.snd.fst.use.ratLe clock
  refine history.pair ?_
  apply Calc.byCase early
  · apply PT.same (PT.const (clock.input.reindex Subtype.val) .tip)
    intro i
    have no : ¬ ((P i.val).trip (r i.val)).1 ≤ t i.val := of_decide_eq_false i.property
    simp only [no,ite_false];rfl
  · exact (rep.snd.pre Subtype.val).some.same (fun i => by
      have ok : ((P i.val).trip (r i.val)).1 ≤ t i.val := of_decide_eq_true i.property
      rw [ite_eq_left ok];rfl)

end OnlineRTSP.Bit
