import Candidate.FirstSame
namespace OnlineRTSP.Deterministic.StartCase
open Network Geo
variable {J : Nat} (p : StartCase J) {r r' : Calendar p.n} {t : Rat}


theorem option_stable {A : Type} {a b : A} {x y : Bool} (eq : a=b) (k : x=y) :
    (if x then none else some a)=(if y then none else some b) := by rw [eq,k]

theorem same_delivery (same : SameUntil r r' t) (back : (p.trip r).1 ≤ t) :
    p.nextOffer r=p.nextOffer r' := by
  obtain ⟨v,w⟩ := p.history same back
  have e := Drive.observance same
  have u : (p.atBase r).wire=(p.atBase r').wire := by
    let view := fun (j : Drive.Journal (Site p.n)) (l : Site p.n → List (Site p.n))
        (z : Site p.n → Bool) =>
      (((List.replicate p.n (),distances p.data),(p.se,Bit.frame p.se p.fine,Bit.frame p.se p.coarse)),
        ((p.line,Drive.done j.2.1,Stored.save (sites p.n) l),(Bit.settings p.cell,j.1,
          Stored.save (sites p.n) z)))
    change view (p.trip r) (p.rest r) (fun x => decide ((p.trip r).1<reveal r x))=
      view (p.trip r') (p.rest r') (fun x => decide ((p.trip r').1<reveal r' x))
    rw [←v,←w]
    have eq : (fun x => decide ((p.trip r).1<reveal r x))=
        (fun x => decide ((p.trip r).1<reveal r' x)) := by
      funext x;rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
      have := e x _ back;grind
    rw [eq]
  have g : (p.atBase r).result=(p.atBase r').result :=
    eq_of_heq (Bit.Arrival.same_result (u:=p.atBase r) (v:=p.atBase r') (by
      unfold Bit.Arrival.source;rw [u];rfl)).2
  exact option_stable g (p.same_ready same back)


end OnlineRTSP.Deterministic.StartCase
