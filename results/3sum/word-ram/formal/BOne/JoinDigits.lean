import BOne.JoinSize

/-! Decode one left row from its mixed-radix ordinal. All local
window fields are functions on fixed finite alphabets. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Join
open Word3 Word3.Ram BOne.Seven BOne.Size BOne.Arrays BOne.Emitter BOne.Screen Finset
variable {p m J b n : ℕ} [hp : Fact p.Prime] (T : Certificate p m J b)
variable {X Y : Type} {B : Context X} {G : Context Y} {π : Y → X} {s : X → ℕ}
    {D : (x : X) → Seven.Data p m (s x)} {P : (x : X) → Certificate.Dye p m (s x)}
    {d : (x : X) → ShiftWord p m J (s x)} {t : (x : X) → Tag p m (s x)}

abbrev LL (T : Certificate p m J b) := Σ a : Letter p m J, Left T a
abbrev RR (T : Certificate p m J b) := Σ a : Letter p m J, Right T a

def lword {n : ℕ} (d : ShiftWord p m J n) (t : Tag p m n) (i : Fin (length T d t)) :=
  Mixed.pair (Left T) (zip d t) ((split T d t).symm (listing T d t i))

def rword {n : ℕ} (d : ShiftWord p m J n) (t : Tag p m n) (v : Seen T d t) :=
  Mixed.pair (Right T) (zip d t) v

abbrev LRead (B : Context X) (s : X → ℕ)
    (d : (x : X) → ShiftWord p m J (s x)) (t : (x : X) → Tag p m (s x))
    (i : (x : X) → Fin (length T (d x) (t x))) :=
  Series B (N:=s) (fun x => lword T (d x) (t x) (i x))
abbrev RRead (B : Context X) (s : X → ℕ)
    (d : (x : X) → ShiftWord p m J (s x)) (t : (x : X) → Tag p m (s x))
    (v : (x : X) → Seen T (d x) (t x)) :=
  Series B (N:=s) (fun x => rword T (d x) (t x) (v x))

theorem count_read (w : Width B s) (h : Series B d) (k : Series B t) :
    NatFast B (count T d t) := Mixed.width_read (Left T) w (h.pair k)

variable {i : (x : X) → Fin (length T (d x) (t x))}
    {v : (x : X) → Seen T (d x) (t x)}

theorem lread (w : Width B s) (h : Series B d) (k : Series B t)
    (a : NatFast B (fun x => (i x).val)) : LRead T B s d t i := by
  have : ∀ z, Nonempty (Left T z) := nonemptyL T
  exact Mixed.lift (Left T) w (h.pair k) a

def lp (x : LL T) := (T.book.decode.parts x.1.1 x.1.2).l x.2.1
def ld (x : LL T) := (T.book.decode.parts x.1.1 x.1.2).leftDelta x.2.1
def rp (x : RR T) := (T.book.decode.parts x.1.1 x.1.2).r x.2
def rd (x : RR T) := (T.book.decode.parts x.1.1 x.1.2).rightDelta x.2
def recv (x : RR T) := (T.book.decode.parts x.1.1 x.1.2).row x.2
def src (x : RR T) := (T.book.decode.parts x.1.1 x.1.2).source x.2

theorem neg_read (w : Width B s) (a : LRead T B s d t i) :
    NatFast B (fun x => negative T (d x) (t x) (i x)) :=
  (a.map (ld T)).pack w Fintype.card_pos (Fintype.equivFin _)

theorem omitted (w : Width B s) (a : RRead T B s d t v) :
    NatFast B (fun x => omitKey T (d x) (t x) (v x)) :=
  (a.map fun x => -rd T x).pack w Fintype.card_pos (Fintype.equivFin _)

end BOne.Join
