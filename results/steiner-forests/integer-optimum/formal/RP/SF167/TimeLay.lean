import RP.SF167.TimeSends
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


def legFn (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial) (s : Stamp T) :=
  joint (quotes g f Y U C s.2) (top C Y s.1.1) (runner g f Y U C s.2)

def redeem (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial)
    (s : Stamp T) (j : Spec V T) : Action g f :=
  fulfill (quotes g f Y U C s.2) (top C Y s.1.1) (radius C Y s.1.2)
    (lengthBound C) (runner g f Y U C s.2) j.1 j.2.1 j.2.2.1 j.2.2.2

theorem Executes.join (h : Executes g f Y U C s.2 N) (a b : V)
    (A : Parcel.Prefix g f H) :
    let e := legFn g f Y U C s a b H A
    Runs Y U C A [link s (a,b)] e.out (e.ticks*clock C N+1) := by
  dsimp only [legFn,joint]
  split
  next e =>
    have hm : push Y U C A (link s (a,b))=(Dispatch.pay A a b,[]) := by
      simp only [push,link,attachOne,ite_eq_left e]
    exact (Runs.done hm).more (Nat.le_add_left ..)
  next e =>
    have hm : push Y U C A (link s (a,b))=(A,[send s.2 a b]) := by
      simp only [push,link,attachOne,ite_eq_right e]
    exact Runs.single hm (h a b A)

theorem Executes.panel (h : Executes g f Y U C s.2 N) (l : List (V × V))
    (A : Parcel.Prefix g f H) :
    let e := Dispatch.panel (legFn g f Y U C s) l H A
    Runs Y U C A (l.map (link s)) e.out (e.ticks*clock C N+l.length) := by
  induction l generalizing A with
  | nil =>
    dsimp only [Dispatch.panel,List.map_nil,List.length_nil]
    rw [Nat.zero_mul]
    exact Runs.skip Y U C A
  | cons a l ih =>
    obtain ⟨a,b⟩ := a
    have he := h.join (s:=s) a b A
    have hd := ih (legFn g f Y U C s a b H A).out
    dsimp only [Dispatch.panel,List.map_cons,List.length_cons]
    rw [Nat.add_mul]
    exact (he.chain hd).more (by omega)

theorem Executes.redeem (h : Executes g f Y U C s.2 N) (j : Spec V T)
    (A : Parcel.Prefix g f H) :
    let e := Road.redeem g f Y U C s j H A
    Runs Y U C A (unpack g f Y U C s j) e.out (e.ticks*clock C N+lengthBound C+1) := by
  let l := legs g f Y U C s j
  let e := Dispatch.panel (legFn g f Y U C s) l H A
  have he := h.panel (s:=s) l A
  have hc : Runs Y U C e.out [mark V j.2.2.1] (claim e.out j.2.2.1) 1 := Runs.done rfl
  exact (he.chain hc).more (Nat.add_le_add_right
    (Nat.add_le_add_left (legs_bound g f Y U C s j) _) _)

theorem ticket_eq (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial)
    (w : Marker V T) :
    ticket g f Y U C w =
      loadOut (redeem g f Y U C w.1 w.2 {w.2.1} (beginAt g f {w.2.1})) := by
  dsimp only [ticket]
  rw [fees_layers]; rfl

end
end Tempo.Road
