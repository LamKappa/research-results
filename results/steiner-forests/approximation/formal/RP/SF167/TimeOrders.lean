import RP.SF167.TimeFirstCargo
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

variable {p : Frame g f H}


structure Train (g : Net V E D) (f : T → Pouch D) where
  left : Finset (V × V)
  roots : Finset V
  stock : Parcel.Prefix g f roots

namespace Train

def data (p : Train g f) := (p.left,p.roots,p.stock.material,p.stock.claims)
def delivered (p : Train g f) := (p.stock.material,p.stock.claims)

instance trainCode [QCode E] (g : Net V E D) (f : T → Pouch D) : QCode (Train g f) where
  word p := QCode.word p.data
  sep := by
    intro a b h
    have he := QCode.sep h
    obtain ⟨l,r,⟨e,j,h1,h2⟩⟩ := a
    obtain ⟨m,s,⟨d,k,g1,g2⟩⟩ := b
    simp only [data,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    rfl

def turn (Y U : T → ℚ) (C : Dial) (X : Finset T) (p : Train g f) : Train g f :=
  if h : p.left.Nonempty then
    let v := highest (weight g f Y U C X) p.left h
    let e := depart (sendBy g f Y U C X) v p.stock
    ⟨p.left.erase v,insert v.1 p.roots,e.out⟩
  else p

def Sound (X : Finset T) (p : Train g f) :=
  Supplied g univ p.left ∧ p.stock.claims ⊆ X

theorem steady (hy : ∀ i ∈ X,0 < Y i) (hc : Clean g f Y U C X) {p : Train g f} (he : Sound X p) :
    Sound X (turn Y U C X p) := by
  rw [turn]
  split
  next hh =>
    let v := highest (weight g f Y U C X) p.left hh
    have hv : g.walk univ v.1 v.2 := he.1 v (highest_ok _ _ hh).1
    exact ⟨fun z hz => he.1 z (mem_erase.mp hz).2,
      (admits hy hc p.stock he.2 (v:=v) hv).1⟩
  exact he

theorem turns (hy : ∀ i ∈ X,0 < Y i) (hc : Clean g f Y U C X) {p : Train g f} (he : Sound X p)
    (n : ℕ) : Sound X ((turn Y U C X)^[n] p) := by
  induction n with
  | zero => exact he
  | succ n ih => rw [iterate_succ_apply'];exact steady hy hc ih

theorem trace (Y U : T → ℚ) (C : Dial) (X : Finset T) (n : ℕ) (p : Train g f) :
    ((turn Y U C X)^[n] p).delivered =
      delivery (loadOut (visit (weight g f Y U C X) (sendBy g f Y U C X)
        n p.left p.roots p.stock).2) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [visit]
    by_cases hh : p.left.Nonempty
    · rw [dite_eq_left hh,iterate_succ_apply,ih,turn,dite_eq_left hh];rfl
    have he : turn Y U C X p=p := dite_eq_right hh
    rw [dite_eq_right hh,iterate_fixed he];rfl

def zero (g : Net V E D) (f : T → Pouch D) (Z : Finset (V × V)) : Train g f :=
  ⟨Z,∅,beginAt g f ∅⟩

theorem loaded (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial)
    (X : Finset T) (Z : Finset (V × V)) :
    ((turn Y U C X)^[Z.card] (zero g f Z)).delivered =
      delivery (Dispatch.loads g f Y U C X Z) :=
  trace Y U C X Z.card (zero g f Z)
end Train
end
end Tempo.Road
