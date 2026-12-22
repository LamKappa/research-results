import RP.SF167.SyncFile
import RP.SF167.SyncBill

namespace Tempo.Joint.Stream
open Finset R67 Function Bin

theorem drop (n : ℕ) (l : List Bool) :
    decode (l.drop n) = decode l / 2^n := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil => simp [decode]
    | cons a l =>
      rw [pow_succ',← Nat.div_div_eq_div_mul]
      change decode (l.drop n)=(Nat.bit a (decode l))/2/2^n
      rw [Nat.bit_div_two,ih]

theorem split (n : ℕ) (l : List Bool) :
    decode (l.take n)+2^n*decode (l.drop n)=decode l := by
  induction n generalizing l with
  | zero => simp [decode]
  | succ n ih =>
    cases l with
    | nil => simp [decode]
    | cons a l =>
      change Nat.bit a (decode (l.take n))+2^(n+1)*decode (l.drop n)=Nat.bit a (decode l)
      rw [Nat.bit_val,Nat.bit_val,pow_succ',mul_assoc,← ih l]
      ring

theorem take (n : ℕ) (l : List Bool) :
    decode (l.take n) = decode l % 2^n := by
  have he := split n l
  rw [drop] at he
  exact Nat.add_right_cancel (he.trans (Nat.mod_add_div _ _).symm)

abbrev State (E : Type) := Finset E × List Bool × Bool
variable {E : Type} [DecidableEq E]
def collapse (s : State E) : Coin.State E := (s.1,decode s.2.1,s.2.2)

noncomputable def roll (a : Menu E) (P : Finset E) (s : List Bool) : State E :=
  match Coin.get a (decode s) with
  | none => (P ∪ a.stop,s,false)
  | some i => (P ∪ a.purchase i,s.drop (bits a.count),true)

noncomputable def tick (k : R67.Program E) (s : State E) :=
  if s.2.2 then roll (k.book s.1) s.1 s.2.1 else s

theorem advance (k : R67.Program E) (s : State E) :
    collapse (tick k s)=Coin.step k (collapse s) := by
  dsimp only [tick,Coin.step,collapse]
  split
  · rw [roll,Coin.roll]
    cases Coin.get (k.book s.1) (decode s.2.1) with
    | none => rfl
    | some i => dsimp only;rw [drop];rfl
  rfl

theorem same (k : R67.Program E) (s : State E) (n : ℕ) :
    collapse ((tick k)^[n] s)=(Coin.step k)^[n] (collapse s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',advance,ih]

theorem suffix (k : R67.Program E) (s : State E) (n : ℕ) :
    ((tick k)^[n] s).2.1 <:+ s.2.1 := by
  induction n with
  | zero => exact List.suffix_refl _
  | succ n ih =>
    rw [iterate_succ_apply',tick]
    split
    · rw [roll]
      split
      · exact ih
      exact (List.drop_suffix ..).trans ih
    exact ih

end Tempo.Joint.Stream

namespace Tempo.Joint
theorem Ready.take {I : Type} {A : I → Type} [∀ i,QCode (A i)]
    {m : I → Scale} {x : I → Word} {n : I → ℕ} {l : ∀ i,List (A i)}
    (hl : Ready m x l) (hn : Ready m x n) :
    Ready m x (fun i => (l i).take (n i)) :=
  (hl.reverse.drop (hl.length.subNat hn)).reverse.change
    fun _ => by rw [← List.reverse_take,List.reverse_reverse]

theorem Ready.suffixes {I : Type} {A : I → Type} [∀ i,QCode (A i)]
    {m : I → Scale} {x : I → Word} {l : ∀ i,List (A i)} (hl : Ready m x l) :
    Capped m x (fun i w => w <:+ l i) :=
  ⟨_,hl.space,fun _ _ hs => room.part _ hs⟩
end Tempo.Joint
