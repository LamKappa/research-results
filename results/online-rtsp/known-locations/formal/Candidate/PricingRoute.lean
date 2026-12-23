import Candidate.MenuSafety
namespace OnlineRTSP.Enclose
open Listing Deterministic

inductive Schedule
| leaf (z : Chart) (m : List Code)
| corner
| node (vertical : Bool) (l r : Schedule)

def Band.first (b : Band) : Band := ⟨b.lo,b.center⟩
def Band.second (b : Band) : Band := ⟨b.center,b.hi⟩
def Tile.field (t : Tile) (d : Bool) := if d then t.y else t.x
def Tile.down (t : Tile) (d : Bool) : Tile :=
  if d then ⟨t.x,t.y.first⟩ else ⟨t.x.first,t.y⟩
def Tile.up (t : Tile) (d : Bool) : Tile :=
  if d then ⟨t.x,t.y.second⟩ else ⟨t.x.second,t.y⟩

def Band.balanced (b : Band) := decide (b.lo+b.hi=b.center+b.center ∧ b.lo<b.hi)
def Tile.earlier (t : Tile) (d : Bool) (p X : Rat) :=
  let b := t.field d
  if d then decide (X≤(read b.lo+read b.hi)/2) else decide (p≤(read b.lo+read b.hi)/2)

def initialBox : Tile := ⟨⟨0,quantum/2⟩,⟨0,quantum⟩⟩

def Schedule.find (p X : Rat) (t : Tile) : Schedule → List Code
| .leaf _ m => m
| .corner => cornerCodes
| .node d l r =>
   if t.earlier d p X then l.find p X (t.down d) else r.find p X (t.up d)

def Schedule.accept (i : Nat) (t : Tile) : Schedule → Bool
| .leaf z m => ordinary i t z m
| .corner => markedCorner i t
| .node d l r => (t.field d).balanced && l.accept i (t.down d) && r.accept i (t.up d)

variable {p X x y u v q w h a b : Rat} {t : Tile} {r s : Jet}
variable {i j : Nat} {c : Code} {l : Line}

theorem start_here (s : Situation p h X w) : Within initialBox p X := by
  have k : read (quantum/2)=1/2 := by decide +kernel
  constructor
  · simp only [initialBox,Band.good,read_zero,k];exact ⟨s.current,s.room⟩
  · simp only [initialBox,Band.good,read_zero,read_unit];exact ⟨Rat.le_of_lt s.live,s.cap⟩

theorem Band.halves {v : Band} (z : v.balanced=true) :
    read v.center=(read v.lo+read v.hi)/2 := by
  have c := congrArg read (of_decide_eq_true z).1
  rw [read_plus,read_plus] at c;grind

theorem Within.split (k : Within t p X) {d : Bool} (bal : (t.field d).balanced=true) :
    (t.earlier d p X=true ∧ Within (t.down d) p X) ∨
    (t.earlier d p X=false ∧ Within (t.up d) p X) := by
  have value := Band.halves bal
  obtain ⟨⟨a,b⟩,⟨j,v⟩⟩ := k
  cases d <;> simp only [Tile.earlier,Tile.field,Tile.down,Tile.up,Bool.false_eq_true,
    ite_true,ite_false,decide_eq_true_eq,decide_eq_false_iff_not] at value ⊢
  · by_cases h : p≤(read t.x.lo+read t.x.hi)/2
    · exact .inl ⟨h,⟨a,by change p≤read t.x.center;grind⟩,⟨j,v⟩⟩
    · exact .inr ⟨h,⟨by change read t.x.center≤p;grind,b⟩,⟨j,v⟩⟩
  · by_cases h : X≤(read t.y.lo+read t.y.hi)/2
    · exact .inl ⟨h,⟨a,b⟩,⟨j,by change X≤read t.y.center;grind⟩⟩
    · exact .inr ⟨h,⟨a,b⟩,⟨by change read t.y.center≤X;grind,v⟩⟩

theorem Schedule.routes {l : Schedule} (k : Within t p X) (s : Situation p h X w)
    (need : h≤p) (ok : l.accept i t=true) : Offered i (l.find p X t) p h X w := by
  induction l generalizing t with
  | leaf z m => exact ordinary_offer k s need ok
  | corner => exact corner_offer k s ok
  | node d l r il ir =>
    simp only [accept,Bool.and_eq_true] at ok
    rw [find]
    rcases k.split ok.1.1 with ⟨e,u⟩|⟨e,u⟩
    · rw [ite_eq_left e];exact il u ok.1.2
    · rw [e,ite_eq_right (by decide)];exact ir u ok.2

end OnlineRTSP.Enclose
