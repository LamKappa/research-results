import RP.SF167.TimeDispatchStep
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

def Runs (Y U : T → ℚ) (C : Dial) (A : Parcel.Prefix g f H)
    (t : List (Job V T)) (B : Parcel.Prefix g f H) (k : ℕ) : Prop :=
  ∀ r, ∃ h ≤ k,(next Y U C)^[h] (A,t++r)=(B,r)

namespace Runs
theorem more (e : Runs Y U C A t A' k) (hk : k≤h) : Runs Y U C A t A' h := by
  intro r
  obtain ⟨n,hn,he⟩ := e r
  exact ⟨n,hn.trans hk,he⟩

theorem skip (Y U : T → ℚ) (C : Dial) (A : Parcel.Prefix g f H) :
    Runs Y U C A [] A 0 := fun _ => ⟨0,le_rfl,rfl⟩

theorem chain (e : Runs Y U C A t A' k) (d : Runs Y U C A' r A'' h) :
    Runs Y U C A (t++r) A'' (k+h) := by
  intro o
  obtain ⟨a,ha,he⟩ := e (r++o)
  obtain ⟨b,hb,hj⟩ := d o
  refine ⟨a+b,Nat.add_le_add ha hb,?_⟩
  rw [List.append_assoc,Nat.add_comm,iterate_add_apply,he,hj]

theorem single (he : push Y U C A i=(A',t)) (e : Runs Y U C A' t A'' k) :
    Runs Y U C A [i] A'' (k+1) := by
  intro r
  obtain ⟨a,ha,hb⟩ := e r
  refine ⟨a+1,Nat.succ_le_succ ha,?_⟩
  rw [iterate_succ_apply]
  change (next Y U C)^[a] (extend (push Y U C A i) r)=_
  rw [he]
  exact hb

theorem done (he : push Y U C A i=(A',[])) : Runs Y U C A [i] A' 1 :=
  single he (skip Y U C A')

theorem finish (e : Runs Y U C A t A' k) (hk : k≤n) :
    (next Y U C)^[n] (A,t)=(A',[]) := by
  obtain ⟨h,hh,he⟩ := e []
  rw [List.append_nil] at he
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (hh.trans hk)
  rw [Nat.add_comm,iterate_add_apply,he]
  exact iterate_fixed (f:=next Y U C) rfl _

end Runs

def fuelCost (C : Dial) (n : ℕ) := n*(lengthBound C+2)+1
def clock (C : Dial) (N : ℕ) := fuelCost C (2*N+1)+1

theorem positive (C : Dial) (N : ℕ) : 1 ≤ clock C N := Nat.le_add_left ..

def runner (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial) (bs : Boxes T) :=
  (layers g f Y U C bs).dispatch

def mainJob (Y U : T → ℚ) (C : Dial) (bs : Boxes T) (x y : V)
    (A : Parcel.Prefix g f H) := runner g f Y U C bs x y H A

def Executes (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial)
    (bs : Boxes T) (N : ℕ) :=
  ∀ {H} (x y : V) (A : Parcel.Prefix g f H), let e := mainJob Y U C bs x y A
    Runs Y U C A [send bs x y] e.out (e.ticks*clock C N)

theorem start_here (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial) (N : ℕ) :
    Executes g f Y U C [] N := by
  intro H x y A
  change Runs Y U C A [send [] x y] (Dispatch.pay A x y) (1*clock C N)
  rw [one_mul]
  exact (Runs.done rfl).more (positive ..)
end
end Tempo.Road
