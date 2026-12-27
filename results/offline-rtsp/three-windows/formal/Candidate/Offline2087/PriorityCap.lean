import Candidate.Offline2087.ForestRoots
namespace Offline2087.Priority
open OnlineRTSP OnlineRTSP.Network Color Channel Offer Quota Island

namespace Request
variable {V : Type} [DecidableEq V] {q : Request V}
    {m : Fraction V V} {x y r v i : V} {a : Tape V} {e : ArcId V} {g : Graph V}
    {s : Slot} {B : Nat} {T : Rat}

variable (q)
def maxCount := (q.vs.length+1)*(q.vs.length+1)
def extract (w : Edge V → Rat) (m : Fraction V V) :=
  ((q.data.net m).best w).1.map orient
def run (w : Edge V → Rat) (T : Rat) :=
  (q.data.sys.route (q.charged w) T q.maxCount).map (q.extract w)

omit [DecidableEq V] in
theorem room : 0<q.maxCount := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
variable {q} {w : Edge V → Rat}

theorem Valid.cost_eq (a : q.Valid) (m : Fraction V V) (w : Edge V → Rat) :
    let t := q.data.net m
    sumOn t.slots (t.quote w)=q.data.sys.bill (q.charged w) m := by
  change sumOn (q.axis.labels.map q.data.stage) _=_
  rw [sum_map]
  apply sumOn_congr;intro i _
  change pay (Network.complete q.vs) (m.X (q.data.origin (q.data.stage i)))
    (q.charged w (q.data.origin (q.data.stage i)))=_
  rw [a.data.origin];rfl

theorem Valid.balanced_at (a : q.Valid) (p : q.data.sys.Directed (q.charged w) T B m) :
    (q.data.net m).Balanced := by
  have n : q.data.sys.Directed q.data.fee (q.data.sys.bill q.data.fee m) B m :=
    ⟨p.resp,p.complete,p.cap,p.price,p.rooted,p.balanced,Rat.le_refl⟩
  exact a.data.balanced n

theorem Valid.selected (a : q.Valid) (n : ∀ e, 0≤w e)
    (p : q.data.sys.Directed (q.charged w) T B m) :
    Forest q (q.extract w m) ∧ sumOn (q.extract w m) w≤T := by
  have k := a.balanced_at p
  obtain ⟨x,y⟩ := k.best n
  refine ⟨a.forest k x,?_⟩
  rw [a.cost_eq] at y
  rw [extract,sum_map];exact Rat.le_trans y p.paid

theorem Valid.succeeds (a : q.Valid) (n : ∀ e, 0≤w e) (T : Rat) :
    match q.run w T with
    | none => ¬∃ m, q.data.sys.Directed (q.charged w) T q.maxCount m
    | some g => Forest q g ∧ sumOn g w≤T := by
  have k := Color.System.route_spec (q.charged w) a.data.input q.room T
  unfold run
  cases e : q.data.sys.route (q.charged w) T q.maxCount with
  | none => rw [e] at k;exact k
  | some m => rw [e] at k;exact a.selected n k

theorem Valid.present (a : q.Valid) (w : Edge V → Rat) (T : Rat) :
    (q.run w T).isSome=true ↔ ∃ m, q.data.sys.Directed (q.charged w) T q.maxCount m := by
  have k := Color.System.route_spec (q.charged w) a.data.input q.room T
  unfold run
  cases e : q.data.sys.route (q.charged w) T q.maxCount with
  | none =>
    rw [e] at k
    exact iff_of_false (by intro a;contradiction) k
  | some m =>
    rw [e] at k
    exact iff_of_true rfl ⟨_,k⟩
end Request
end Offline2087.Priority
