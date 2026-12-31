import RP.SF165.Rate.Margins

/-! The executable leaf checker. Only exact rational operations are used, including
on the fourteen-dimensional blends. The price cross checks range over both
availability flags and do not choose a new action for a different bill. -/
namespace R65.Rate
open Cfg

structure Raw where
  v : ℚ
  vt : ℚ
  K : ℚ
  D : ℚ
  N : ℚ
  choices : List Lengths
  actual : Mix
  alternate : Mix

def noTime : Lengths := ⟨0,0,0,0⟩
def noRaw : Raw := ⟨0,0,0,0,0,[],[],[]⟩

def timeIndex (g : Signal) (b : Branch) : ℕ :=
  (if b.timing then (if g.send then 6 else 2) else 0) + 2*b.mode.val + b.second.toNat

def Raw.read (k : Kind) (miss : Bool) (g : Signal) (z : Raw) : Body :=
  ⟨z.v,z.vt,z.K,z.D,z.N,fun b => (z.choices[timeIndex g b]?).getD noTime,
   fun actual => if miss then idle else
     blend (g.role k actual) (if actual || !k.pr then z.actual else z.alternate)⟩

def Raw.ok (k : Kind) (miss : Bool) (g : Signal) (z : Raw) : Prop :=
  z.choices.length = (if flexible k miss then (branches g).length else 0) ∧
  (if miss then z.actual = [] else z.actual.ok (g.role k true)) ∧
  (if !miss && k.pr then z.alternate.ok (g.role k false) else z.alternate = [])
instance (k : Kind) (miss : Bool) (g : Signal) (z : Raw) : Decidable (z.ok k miss g) := by
  unfold Raw.ok; infer_instance

abbrev Bank := List Raw

def raw (B : Bank) (miss : Bool) (j : Index) : Raw :=
   (B[(if miss then 10 else 0)+j.val]?).getD noRaw

def read (k : Kind) (B : Bank) (miss : Bool) (j : Index) : Body :=
  (raw B miss j).read k miss (signal miss j)

def SideOK (k : Kind) (B : Bank) (miss : Bool) : Prop :=
  Votes (read k B miss) ∧
  ∀ j : Index, (raw B miss j).ok k miss (signal miss j) ∧
    (row miss (read k B miss) j).bounds k miss ∧
    timed k miss (signal miss j) (read k B miss j)
instance (k : Kind) (B : Bank) (miss : Bool) : Decidable (SideOK k B miss) := by
  unfold SideOK; infer_instance

def BankOK (k : Kind) (B : Bank) : Prop :=
  B.length = 20 ∧ SideOK k B false ∧ SideOK k B true
instance (k : Kind) (B : Bank) : Decidable (BankOK k B) := by unfold BankOK; infer_instance

abbrev Patch := Three Point

def minimum (p : Patch) := min (p 0).s (min (p 1).s (p 2).s)
def panels (k : Kind) (p : Patch) (ignore : Bool) : Three Board :=
  fun i => guard k (minimum p) ignore (p i)

def PatchOK (k : Kind) (p : Patch) (low : Bool) :=
  ∀ i, Valid k (p i).s (p i).f ∧
    (if low then (p i).f ≤ 1/2 else 1/2 ≤ (p i).f)
instance (k : Kind) (p : Patch) (low : Bool) : Decidable (PatchOK k p low) := by
  unfold PatchOK; infer_instance

structure Cell where
  low : Bool
  ignore : Bool
  price : Three Bank

def CrossOK (k : Kind) (P Q : Board) (B E : Bank) (miss : Bool) :=
  ∀ j : Index, Polar k miss (signal miss j) P Q (read k B miss j) (read k E miss j)
instance (k : Kind) (P Q : Board) (B E : Bank) (miss : Bool) :
    Decidable (CrossOK k P Q B E miss) := by unfold CrossOK; infer_instance

def AllCross (k : Kind) (g : Three Board) (b : Three Bank) :=
  ∀ ij ∈ checks, ∀ miss : Bool, CrossOK k (g ij.1) (g ij.2) (b ij.1) (b ij.2) miss
instance (k : Kind) (g : Three Board) (b : Three Bank) : Decidable (AllCross k g b) := by
  unfold AllCross; infer_instance

def Cell.OK (k : Kind) (p : Patch) (c : Cell) :=
  PatchOK k p c.low ∧ (∀ i, BankOK k (c.price i)) ∧
    AllCross k (panels k p c.ignore) c.price
instance (k : Kind) (p : Patch) (c : Cell) : Decidable (c.OK k p) := by
  unfold Cell.OK; infer_instance

def check (k : Kind) (p : Patch) (c : Cell) := decide (c.OK k p)

end R65.Rate
