import Candidate.ReadPayment
namespace OnlineRTSP.Bit
open Network Stack
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool vs roots late hi l u : ∀ i, List (V i)}
    {o x y : ∀ i, V i} {e : ∀ i, Edge (V i)} {w : ∀ i, Edge (V i) → Rat}
    {g h : ∀ i, Graph (V i)} {trail : ∀ i, Branch.Trail (V i)} {idx : I → Nat}

variable {a : ∀ i, V i} {fixes need marks : ∀ i, List (V i)}
    {d : ∀ i, Space (V i)} {pending : ∀ i, V i → Bool}
    {rides : ∀ i, List (V i) × List (V i)}
variable {R q B cost bill : I → Rat} {st : ∀ i, List (V i × Rat)} {at0 : I → Rat}

variable {live left early : ∀ i, List (V i)} {kind : I → Bool}

variable {r : ∀ i, V i → Rat} {time part H W shift alpha : I → Rat}
    {ep : ∀ i, Refill.Episode (V i)} {jour : ∀ i, Refill.Tour (V i)}


theorem Pool.follow (base : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (dates : Apply n s r) (root : Calc n s o) (jobs : Calc n s left) (now : Ready n s time)
    (keep : Ready n s kind) (share : Ready n s q) (coeff : Ready n s alpha)
    (size : Ready n s B) (credit : Ready n s H) :
    Calc n s (fun i => Refill.follow (d i) (pool i) (o i) (left i) (kind i)
      (q i) (alpha i) (B i) (H i) (r i) (time i)) := by
  have W := base.quoted metric dates root jobs now
  have debit := share.ratMul size
  have cont := base.stay metric dates root jobs now share size
  have attempt := base.perform metric root now debit cont
  have tour := attempt.pair (now.const ([] : List Refill.Check)).calc
  have reward0 := W.saving size share
  have first := tour.pair (reward0.pair (now.const (0:Rat))).calc
  have leave := base.exitVisit metric dates root jobs now share coeff size
  have charge := Calc.blended size W share coeff leave.snd
  have update := Calc.updated credit debit (W.ratMin size) leave.snd
  have second := leave.pair ((debit.ratSub charge).pair update).calc
  exact Calc.ifThen keep first second

end OnlineRTSP.Bit
namespace OnlineRTSP.Drive
open Network
variable {V : Type} {d : Space V} {r r' : V → Rat} {o x y z : V}
    {t u v w h : Rat} {s a b c : Script V} {l m : List V}


theorem Runs.clockwise (q : Runs d r x t s y u) {e : Tick V} (m : e ∈ s) :
    t ≤ e.1 ∧ e.1 ≤ u := by
  induction s generalizing x t with
  | nil => contradiction
  | cons z s ih =>
    obtain ⟨b,v,c⟩ := z
    obtain ⟨a,_,rest⟩ := q
    have k : b ≤ (if c then b else b+d.d x v) := by have := d.pos x v;split <;> grind
    rcases List.mem_cons.mp m with rfl|p
    · exact ⟨a,Rat.le_trans k (Runs.later rest)⟩
    · have g := ih rest p
      exact ⟨Rat.le_trans a (Rat.le_trans k g.1),g.2⟩

theorem Runs.visible (q : Runs d r x t s y u) (h : Rat) :
    s.filter (fun e => decide (e.1 ≤ h))=throughTime h s := by
  induction s generalizing x t with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨b,v,c⟩ := a
    obtain ⟨_,_,rest⟩ := q
    have k : b ≤ (if c then b else b+d.d x v) := by have := d.pos x v;split <;> grind
    by_cases z : b ≤ h
    · rw [List.filter_cons,ite_eq_left (decide_eq_true z),ih rest]
      simp [throughTime,List.takeWhile,z]
    · have e : s.filter (fun e => decide (e.1 ≤ h))=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro f p
        have q := Rat.le_trans k (Runs.clockwise rest p).1
        simp [show ¬ f.1 ≤ h by grind]
      simp [throughTime,List.takeWhile,e,z]

end OnlineRTSP.Drive
