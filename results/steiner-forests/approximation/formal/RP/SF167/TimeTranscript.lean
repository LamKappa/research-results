import RP.SF167.TimeResume
namespace Tempo.Road
open R67 R67.Net R67.Net.Band R67.Parcel R67.Parcel.Bucket R67.Parcel.Dispatch Finset
variable {V E D T : Type} [Fintype V] [DecidableEq V] [QCode V]
    [Fintype E] [DecidableEq E] [DecidableEq T] [QCode T]
    {g : Net V E D} {f : T → Pouch D}
    {X S L : Finset T} {Y U : T → ℚ} {q : V → V → ℚ}
    {C : Dial} {d : Chart} {m : Scale}

noncomputable section
open scoped Classical


variable {bs : Boxes T} {z : Finset T × Finset T}

variable {H : Finset V} {A A' : Parcel.Prefix g f H} {s : Stamp T}
    {a b v : V} {n N : ℕ} {l : List (V × V)}

variable {A'' : Parcel.Prefix g f H} {i : Job V T} {t r : List (Job V T)} {k h : ℕ}
open Function


theorem send_eq (Y U : T → ℚ) (C : Dial) (s : Stamp T) (a b : V)
    (A : Parcel.Prefix g f H) :
    mainJob Y U C (s.1::s.2) a b A =
      guard a b ((drive g f Y U C s).fee (track g f Y U C s a b) + 4*radius C Y s.1.2)
      (ride g f Y U C s (2*s.1.2.card+1) a (track g f Y U C s a b)) H A := by
  change routeUp s.1.1 s.1.2 (layers g f Y U C s.2).cost Y U C
    (runner g f Y U C s.2) a b H A=_
  rw [fees_layers,routeUp,higher,routeBy,Desk.square_eq (by simp)]
  rfl

theorem Runs.within (h : Runs Y U C A t A' (n*clock C N+fuelCost C k+1))
    (hk : k ≤ 2*N+1) : Runs Y U C A t A' ((n+1)*clock C N) := by
  apply h.more
  rw [Nat.succ_mul,Nat.add_assoc]
  exact Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _) _) _

theorem Executes.cons (h : Executes g f Y U C bs N) (hz : z.2.card ≤ N) :
    Executes g f Y U C (z::bs) N := by
  intro H x y A
  dsimp only
  rw [send_eq Y U C (z,bs),Dispatch.guard]
  split
  next he =>
    have hm : push Y U C A (send (z::bs) x y)=(Dispatch.pay A x y,[]) := by
      change openGate Y U C A (z,bs) x y=_
      dsimp only [openGate];rw [ite_eq_left he]
    change Runs _ _ _ _ _ _ (1*clock C N)
    rw [one_mul]
    exact (Runs.done hm).more (positive ..)
  next he =>
    let s : Stamp T := (z,bs)
    let l := track g f Y U C s x y
    have hm : push Y U C A (send (z::bs) x y)=(A,[resume s x y x l.length]) := by
      change openGate Y U C A (z,bs) x y=_
      dsimp only [openGate];rw [ite_eq_right he]
    have hu := h.ride (s:=s) x y x A _ l ⟨[],rfl⟩ (track_bound ..)
    exact (Runs.single hm hu).within
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hz) 1)

theorem executes (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial)
    (he : Inside X bs) :
    Executes g f Y U C bs X.card := by
  induction bs with
  | nil => exact start_here _ _ _ _ _ _
  | cons z bs ih =>
    exact Executes.cons (ih he.shift) (card_le_card (he z List.mem_cons_self).2)
end
end Tempo.Road
