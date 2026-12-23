import Candidate.PublicMap
namespace OnlineRTSP.Controller
open Network Geo Dilation
variable {n J : Nat} {d : Data n} {r : Calendar n} {u k w : Rat}

open Drive

theorem one_pos (p : 0<u) : (0:Rat)<1/u := by
  have e := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt p)
  have f : 0≤1/u := by
    apply Rat.le_of_mul_le_mul_right _ p
    rw [e,Rat.zero_mul];decide
  have h : 1/u≠0 := by intro a;rw [a,Rat.zero_mul] at e;contradiction
  grind

theorem agree {r' : Calendar n} (p : 0<k) (v : SameUntil r r' u) :
    SameUntil (changeClock k r) (changeClock k r') (k*u) := by
  intro i
  have h := congrArg (Option.map (fun t => k*t)) (v i)
  unfold Released changeClock
  simp only [Dilation.cancel_pos p]
  unfold Released at h
  split at h <;> split at h <;> simp_all

theorem valid_time (p : 0<k) (v : OnlineRTSP.Valid r) :
    OnlineRTSP.Valid (changeClock k r) :=
  fun _ => Rat.mul_nonneg (Rat.le_of_lt p) (v _)

theorem originally (p : 0<k) (q : 0<w) (inv : w*k=1)
    {path : Script (Site n)} (zero : ZeroWork d)
    (h : Runs (Network.geometry (convert k p d)) (reveal (changeClock k r)) none 0 path none u)
    (all : (done path).Perm (sites n)) :
    let out := issue (Dilation.stretch w path)
    Good d r out ∧ makespan d out≤w*u := by
  rw [reveal_commutes] at h
  exact Dilation.translate (f:=fun _ => path) p q inv zero h all

abbrev Plan (b : Nat) := {n : Nat} → MapData n → Seed b → Calendar n → Rat × Drive.Script (Site n)

def Visible (a : Calendar n → Rat × Drive.Script (Site n)) : Prop :=
  ∀ r r', OnlineRTSP.Valid r → OnlineRTSP.Valid r' → ∀ t, SameUntil r r' t →
    throughTime t (a r).2=throughTime t (a r').2

def Feasible (d : Data n) (r : Calendar n) (a : Rat × Drive.Script (Site n)) : Prop :=
  Runs (geometry d) (reveal r) none 0 a.2 none a.1 ∧ (done a.2).Perm (sites n)

theorem visible_scale (p : 0<k) (q : 0<w) (inv : w*k=1)
    {a : Calendar n → Rat × Script (Site n)} (h : Visible a) :
    Knows (fun r => issue (Dilation.stretch w (a (changeClock k r)).2)) := by
  intro r r' v v' t pre
  have z := congrArg (Dilation.stretch w) (h _ _ (valid_time p v) (valid_time p v') _ (agree p pre))
  rw [←scaled_past q,←scaled_past q,unscale inv] at z
  rw [cut_issue,cut_issue,z]

end OnlineRTSP.Controller

