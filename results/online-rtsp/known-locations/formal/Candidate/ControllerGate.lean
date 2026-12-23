import Candidate.CalendarUnits
namespace OnlineRTSP.Controller
open Network Geo Dilation
variable {n J : Nat} {d : Data n} {r : Calendar n} {u k w : Rat}

variable {b : Nat} {m : MapData n} {plan : Plan b}

structure UnitInput (m : MapData n) (J : Nat) : Prop where
  proper : m.Correct J
  unit : m.price=1
  strict : Strict m.data
  zero : ZeroWork m.data
  size : 0<n

def Covers (plan : Plan b) (m : MapData n) : Prop :=
  (∀ e, Visible (plan m e)) ∧ ∀ e r, OnlineRTSP.Valid r → Feasible m.data r (plan m e r)

def Point (plan : Plan b) (m : MapData n) (c : Rat) :=
  Covers plan m ∧ ∀ r, OnlineRTSP.Valid r → ∀ e, (plan m e r).1≤c*OPT m.data r

def Average (plan : Plan b) (m : MapData n) (c : Rat) :=
  Covers plan m ∧ ∀ r, OnlineRTSP.Valid r → mean (fun e => (plan m e r).1)≤c*OPT m.data r

def shrink (m : MapData n) (p : 0<m.price) :=
  m.scaled (1/m.price) (one_pos p)

theorem fit (valid : m.Correct J) (p : 0<m.price) (str : Strict m.data)
    (zero : ZeroWork m.data) (size : 0<n) : UnitInput (shrink m p) J := by
  have z := MapData.valid_scaled valid (one_pos p) (Rat.div_mul_cancel (Rat.ne_of_gt p))
  exact ⟨z.1,z.2.1,remains_strict str (one_pos p),stays_empty zero (one_pos p),size⟩

def policyAt (plan : Plan b) (m : MapData n) (p : 0<m.price)
    (e : Seed b) (r : Calendar n) :=
  Drive.issue (Dilation.stretch m.price (plan (shrink m p) e (changeClock (1/m.price) r)).2)

def decideAt (plan : Plan b) (m : MapData n) : Seed b → Calendar n → Log n :=
  if p : 0<m.price then policyAt plan m p else fun _ r => Drive.issue (m.waitAll (reveal r)).2

def program (J : Nat) (plan : Plan b) : Policy b :=
  fun d => decideAt plan (make d J)

theorem ratio_inverse (p : 0<u) : u*(1/u)=1 := by
  rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt p)]

theorem Covers.scales_back (p : 0<m.price) (a : Covers plan (shrink m p)) (zero : ZeroWork m.data)
    (e : Seed b) (valid : OnlineRTSP.Valid r) :
    let out := policyAt plan m p e r
    Good m.data r out ∧ makespan m.data out≤m.price*(plan (shrink m p) e (changeClock (1/m.price) r)).1 := by
  have v := a.2 e _ (valid_time (one_pos p) valid)
  exact originally (one_pos p) p (ratio_inverse p) zero v.1 v.2

theorem Covers.safe (p : 0<m.price) (a : Covers plan (shrink m p)) (zero : ZeroWork m.data) :
    SoundOn m.data (policyAt plan m p) :=
  ⟨fun e => visible_scale (one_pos p) p (ratio_inverse p) (a.1 e),
   fun e _ v => (a.scales_back p zero e v).1⟩

end OnlineRTSP.Controller

