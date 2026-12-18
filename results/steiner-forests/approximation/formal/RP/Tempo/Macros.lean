import RP.Tempo.Transfer
namespace Tempo.Stack
open Port Bin Cell

def erase := transfer .erase
def save := transfer .move
def duplicate := transfer .copy
def back := perm .top save
def clone := perm .top duplicate
def clearTmp := perm .top erase
def store := perm .aux save
def fetch := perm .aux back

def price (a : Cell) := 14*a.wire.length+5
variable (a : Cell) (A B P : Tape)

theorem erase_ok : Does erase (state (a.wire++A) B P) (state A B P) (price a) :=
  transport .erase .. 
theorem save_ok :
    Does save (state (a.wire++A) B P) (state A (a.wire++B) P) (price a) :=
  transport .move .. 
theorem dup_ok : Does duplicate
    (state (a.wire++A) B P) (state (a.wire++A) (a.wire++B) P) (price a) :=
  transport .copy .. 
theorem back_ok : Does back
    (state A (a.wire++B) P) (state (a.wire++A) B P) (price a) :=
  (save_ok a B A P).rename .top
theorem clone_ok : Does clone
    (state A (a.wire++B) P) (state (a.wire++A) (a.wire++B) P) (price a) :=
  (dup_ok a B A P).rename .top
theorem clear_ok : Does clearTmp
    (state A (a.wire++B) P) (state A B P) (price a) :=
  (erase_ok a B A P).rename .top
theorem store_ok : Does store
    (state (a.wire++A) B P) (state A B (a.wire++P)) (price a) :=
  (save_ok a A P B).rename .aux
theorem fetch_ok : Does fetch
    (state A B (a.wire++P)) (state (a.wire++A) B P) (price a) :=
  (back_ok a A P B).rename .aux

theorem mark (d : Bool) :
    Does (.push data d) (state A B P) (state (d::A) B P) 1 :=
  Does.byTime (.push ..)
theorem unmark (d : Bool) :
    Does (.pop data) (state (d::A) B P) (state A B P) 1 :=
  Does.byTime (.pop ..)
theorem remember (d : Bool) :
    Does (.push todo d) (state A B P) (state A B (d::P)) 1 :=
  Does.byTime (.push ..)
theorem forget (d : Bool) :
    Does (.pop todo) (state A B (d::P)) (state A B P) 1 :=
  Does.byTime (.pop ..)

def print : Tape → Cmd
  | [] => .skip
  | b::r => print r ⨟ .push data b

theorem print_ok (w : Tape) :
    Does (print w) (state A B P) (state (w++A) B P) (2*w.length+1) := by
  induction w with
  | nil => exact Does.byTime (.skip _)
  | cons b w ih =>
    rw [print,List.length_cons]
    exact (ih.next (mark _ _ _ b)).enlarge (by omega)

def Processor (p : Cmd) (x y : Cell) (n : ℕ) :=
  ∀ A B P, Does p (state (x.wire++A) B P) (state (y.wire++A) B P) n

def Combining (p q : Cmd) := duplicate ⨟ p ⨟ store ⨟ back ⨟ q ⨟ fetch ⨟ .push data true

theorem bind_cost {c d : Cmd} {x y z : Cell} {m n : ℕ}
    (hp : Processor c x y m) (hq : Processor d y z n) :
    Processor (c ⨟ d) x z (1+m+n) :=
  fun _ _ _ => (hp _ _ _).next (hq ..)

theorem combined {c d : Cmd} {x y z : Cell} {m n : ℕ}
    (hp : Processor c x y m) (hq : Processor d x z n) :
    Processor (Combining c d) x (node y z) (27+m+n+28*(x.wire.length+y.wire.length)) := by
  intro A B P
  have h := (dup_ok x A B P).next ((hp _ _ _).next ((store_ok y _ _ _).next
    ((back_ok x _ _ _).next ((hq _ _ _).next ((fetch_ok y _ _ _).next (mark _ _ _ true))))))
  simp only [wire,List.cons_append,List.append_assoc]
  exact h.enlarge (by unfold price;omega)
end Tempo.Stack
