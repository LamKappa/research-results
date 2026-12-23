import Candidate.ArrivalMachine
namespace OnlineRTSP.Bit.Arrival
open Stack
variable {J : Nat}

theorem same_result {u v : Arrival J} (e : pack u.source=pack v.source) :
    u.n=v.n ∧ HEq u.result v.result := by
  obtain ⟨vm,_,run⟩ := verified J
  obtain ⟨_,a,_⟩ := (run u).1
  obtain ⟨_,b,_⟩ := (run v).1
  rw [e] at a
  have out := (Machine.Sends.unique a b).2
  have k := (same_packet (x:=u.source) (y:=v.source) (u:=[]) (v:=[]) (by simp only [List.append_nil,e])).1
  have l : encode (List.replicate u.n ())=encode (List.replicate v.n ()) := (Expr.node.inj (Expr.node.inj (Expr.node.inj k).1).1).1
  letI : Faithful Unit := ⟨fun {_ _} _ => rfl⟩
  have eq : u.n=v.n := by
    have z := congrArg List.length (Faithful.inj l)
    simpa only [List.length_replicate] using z
  refine ⟨eq,?_⟩
  generalize u.result=aa at out ⊢
  generalize v.result=bb at out ⊢
  revert aa bb
  rw [eq]
  exact fun _ _ h => heq_of_eq (encoded_only h)

def rerun (p : Arrival J) (r : Calendar p.n) : Arrival J := {p with r:=r}

theorem fixed_past (p : Arrival J) (r : Calendar p.n)
    (seen : ∀ z, p.time < p.r z ↔ p.time < r z) :
    (p.rerun r).result=p.result := by
  have key : (fun z => decide (p.time < Geo.reveal p.r z)) =
      (fun z => decide (p.time < Geo.reveal r z)) := by
    funext z
    cases z with
    | none => rfl
    | some i =>
      rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
      exact seen i
  have eq : (p.rerun r).wire=p.wire := by unfold wire rerun;dsimp only;rw [key]
  exact eq_of_heq (same_result (u:=p.rerun r) (v:=p) (by rw [source,source,eq];rfl)).2

end OnlineRTSP.Bit.Arrival
