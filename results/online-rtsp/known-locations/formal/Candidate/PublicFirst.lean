import Candidate.ScriptThrough
namespace OnlineRTSP.Bit
open Stack Network Deterministic
variable {J : Nat}

theorem decision_equal (p : StartCase J) {r r' : Calendar p.n} {t : Rat}
    (same : SameUntil r r' t) : decisionNow p r t=decisionNow p r' t := by
  unfold decisionNow
  apply Prod.ext
  · exact p.prelude_same same
  · dsimp only
    by_cases early : (p.trip r).1 ≤ t
    · obtain ⟨a,b⟩ := p.history same early
      have e := p.same_delivery same early
      rw [a,b,e];rfl
    · have other : ¬ (p.trip r').1 ≤ t := by
        intro z
        have k := (p.history (r:=r') (r':=r) (t:=t) (fun i => (same i).symm) z).1
        exact early (k ▸ z)
      rw [ite_eq_right early,ite_eq_right other];rfl

def announcements {n : Nat} (v : Snapshot n) : Site n → Option Rat
  | none => some 0
  | some x => v x

theorem fill {n : Nat} (t : Rat) (v : Snapshot n) (x : Site n) :
    (announcements v x).getD (alarm t+1)=Geo.reveal (dummy t v) x := by
  cases x <;> rfl

structure Alert (J : Nat) where
  fixed : StartCase J
  stamp : Rat
  heard : Snapshot fixed.n

namespace Alert

def wire (v : Alert J) :=
  (((List.replicate v.fixed.n (),distances v.fixed.data),(v.fixed.se,frame v.fixed.se v.fixed.fine,
      frame v.fixed.se v.fixed.coarse)),
    ((v.fixed.line,settings v.fixed.cell,penalty v.fixed.cell.target),
      v.stamp,Stored.save (sites v.fixed.n) (announcements v.heard)))

def output (v : Alert J) := decisionNow v.fixed (dummy v.stamp v.heard) v.stamp

theorem supply {N : Alert J → Nat} {Z : Alert J → Expr} (u : Calc N Z wire) :
    StartRead N Z fixed (fun v => dummy v.stamp v.heard) := by
  have dim : Unary N Z (fun v => v.fixed.n) := u.fst.fst.fst.use
  have matrix : Ready N Z (fun v => distances v.fixed.data) :=
    u.fst.fst.snd.use.same (fun _ => rfl)
  have metric : Apply N Z (fun v => fare (geometry v.fixed.data)) :=
    Unary.fares (I:=Alert J) (n:=N) (s:=Z) (m:=fun v => v.fixed.n)
      (d:=fun v => v.fixed.data) dim matrix
  have h : Ground N Z (fun v => geometry v.fixed.data) (fun v => sites v.fixed.n)
      (fun v => v.fixed.se) :=
    ⟨dim.pool,metric,u.fst.snd.fst,fun v => v.fixed.metric.assembly.data⟩
  have a : Scan N Z (fun v => v.fixed.se) (fun v => v.fixed.fine) := u.fst.snd.snd.fst
  have b : Scan N Z (fun v => v.fixed.se) (fun v => v.fixed.coarse) := u.fst.snd.snd.snd
  have line : Calc N Z (fun v => v.fixed.line) := u.snd.fst.fst
  have params : Ready N Z (fun v => settings v.fixed.cell) := u.snd.fst.snd.fst.use
  have price : Ready N Z (fun v => penalty v.fixed.cell.target) := u.snd.fst.snd.snd.use
  have present := h.vertices.lookup (f:=fun v => announcements v.heard) u.snd.snd.snd
    (u.code.const (none : Option Rat)).calc
  have t : Ready N Z stamp := u.snd.snd.fst.use
  have default0 : Ready N Z (fun v => alarm v.stamp+1) :=
    ((t.ratAdd t).ratAdd (t.const 1)).ratAdd (t.const 1)
  have dates : Apply N Z (fun v => Geo.reveal (dummy v.stamp v.heard)) := by
    intro L ctx p x prev val
    exact ((present p x prev val).getD (default0.pull p prev).calc).same (fun _ => fill ..)
  exact StartRead.mk (J:=J) (I:=Alert J) (n:=N) (s:=Z) (P:=fixed)
    (r:=fun v => dummy v.stamp v.heard) h a b line params price dates

theorem code (J : Nat) :
    Calc (fun v : Alert J => width v.wire) (fun v => encode v.wire) output := by
  have u := Calc.identity (wire (J:=J))
  exact (supply u).present (t:=stamp) u.snd.snd.fst.use

def atClock (p : StartCase J) (r : Calendar p.n) (t : Rat) : Alert J :=
  ⟨p,t,Released r t⟩

theorem exact_message (p : StartCase J) (r : Calendar p.n) {t : Rat} (pos : 0 ≤ t) :
    (atClock p r t).output=decisionNow p r t :=
  (decision_equal p (dummy_same r pos (wake_spec r pos).1)).symm

theorem verified (J : Nat) :
    ∃ (vm : Machine) (q : Poly), ∀ p : StartCase J, PrefixInput.DoneThroughReturn p ∧
      ∀ r t, 0 ≤ t → let msg := pack (encode (atClock p r t).wire)
        ∃ k, vm.Sends msg k (pack (encode (decisionNow p r t))) ∧ k ≤ q.atN msg.length := by
  obtain ⟨vm,q,m⟩ := (code J).machine
  refine ⟨vm,q,fun p => ⟨PrefixInput.proof_at p,?_⟩⟩
  intro r t pos
  obtain ⟨k,w,b⟩ := m (atClock p r t)
  rw [exact_message p r pos] at w
  exact ⟨k,w,b⟩

end Alert
end OnlineRTSP.Bit
