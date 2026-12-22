import RP.SF167.TimeInstructions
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


abbrev Frame (g : Net V E D) (f : T → Pouch D) (H : Finset V) :=
  Parcel.Prefix g f H × List (Job V T)

section
variable (Y U : T → ℚ) (C : Dial) (A : Parcel.Prefix g f H)

def openGate (s : Stamp T) (a b : V) : Frame g f H :=
  let l := track g f Y U C s a b
  if Dispatch.bill A a b ≤ (drive g f Y U C s).fee l + 4*radius C Y s.1.2 then
    (Dispatch.pay A a b,[])
  else (A,[resume s a b a l.length])

def startOne (bs : Boxes T) (a b : V) : Frame g f H :=
  match bs with
  | [] => (Dispatch.pay A a b,[])
  | z::r => openGate Y U C A (z,r) a b

def attachOne (s : Stamp T) (a b : V) : Frame g f H :=
  if Dispatch.bill A a b ≤ jointPrice g (quotes g f Y U C s.2) (top C Y s.1.1) a b then
    (Dispatch.pay A a b,[])
  else (A,[send s.2 a b])

def onItem (s : Stamp T) (a b x : V)
    (j : ↥(strip g f Y U C s)) (l : List ↥(strip g f Y U C s)) : Frame g f H :=
  let d := drive g f Y U C s
  match (shortcuts d U (radius C Y s.1.2) A x (j::l)).head? with
  | some ((_,i,r),v) => (via A x v (d.dst i),[resume s a b (d.dst i) r.length])
  | none => (A,unpack g f Y U C s j.val ++ [resume s a b (d.dst j) l.length])

def followOne (s : Stamp T) (a b x : V) (l : List ↥(strip g f Y U C s)) : Frame g f H :=
  match l with
  | [] => (A,[])
  | j::r => onItem Y U C A s a b x j r

def returnTo (s : Stamp T) (a b x : V) (n : ℕ) : Frame g f H :=
  let l := track g f Y U C s a b
  followOne Y U C A s a b x (l.drop (l.length - n))

def push : Job V T → Frame g f H
  | .inl (r,x,y) => startOne Y U C A r x y
  | .inr (.inl (s,x,y)) => attachOne Y U C A s x y
  | .inr (.inr (.inl (s,x,y,v,n))) => returnTo Y U C A s x y v n
  | .inr (.inr (.inr M)) => (claim A M,[])

def extend (F : Frame g f H) (l : List (Job V T)) : Frame g f H := (F.1,F.2++l)

def next (p : Frame g f H) : Frame g f H :=
  match p.2 with
  | [] => p
  | a::l => extend (push Y U C p.1 a) l
end

theorem same_tail {α : Type} {l l' : List α} (e : l <:+ l') :
    l'.drop (l'.length-l.length)=l := by
  obtain ⟨w,rfl⟩ := e
  simp
theorem return_eq {l : List ↥(strip g f Y U C s)}
    (e : l <:+ track g f Y U C s a b) :
    returnTo Y U C A s a b v l.length=followOne Y U C A s a b v l := by
  dsimp only [returnTo]
  rw [same_tail e]

end
end Tempo.Road
