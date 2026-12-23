import StaticCore.OddDetector
namespace OnlineRTSP.Flow
open Network Join

variable {V E : Type}

abbrev Current (E : Type) := E → Int
def bit (c : Mask V) (v : V) : Rat := if c v then 1 else 0
def drop (c : Mask V) (a b : V) := bit c a-bit c b
def net (p : Instance V E) (l : List E) (f : Current E) (c : Mask V) :=
  sumOn l (fun i => (f i:Rat)*drop c (p.ends i).1 (p.ends i).2)

def capacity (l : List E) (w : E → Nat) (f : Current E) :=
  ∀ i ∈ l, -(w i:Int) ≤ f i ∧ f i ≤ (w i:Int)

def edgeOut (p : Instance V E) (w : E → Nat) (c : Mask V) :=
  chooseOn (cross p c) (cents w)

def fits (p : Instance V E) (l : List E) (w : E → Nat)
    (a b : V) (f : Current E) (amount : Nat) :=
  capacity l w f ∧ ∀ c : Mask V, net p l f c=(amount:Rat)*drop c a b

def separates (a b : V) (c : Mask V) := c a=true ∧ c b=false

def forward (p : Instance V E) (f : Current E) (w : E → Nat)
    (c : Mask V) (i : E) :=
  c (p.ends i).1=true ∧ c (p.ends i).2=false ∧ f i < w i
def backward (p : Instance V E) (f : Current E) (w : E → Nat)
    (c : Mask V) (i : E) :=
  c (p.ends i).2=true ∧ c (p.ends i).1=false ∧ -(w i:Int) < f i

def available (p : Instance V E) (w : E → Nat) (f : Current E) (c : Mask V) (i : E) :=
  (c (p.ends i).1 && !c (p.ends i).2 && decide (f i < w i)) ||
  (c (p.ends i).2 && !c (p.ends i).1 && decide (-(w i:Int) < f i))

theorem possible (p : Instance V E) (w : E → Nat) (f : Current E) (c : Mask V) (i : E) :
    available p w f c i=true ↔ forward p f w c i ∨ backward p f w c i := by
  unfold available forward backward;grind

variable {p : Instance V E} {l : List E} {w : E → Nat} {a b : V}
    {f : Current E} {amount : Nat}

theorem signed_cut {i : E} (m : i ∈ l) (legal : capacity l w f) (p : Instance V E) (c : Mask V) :
    (f i:Rat)*drop c (p.ends i).1 (p.ends i).2 ≤ edgeOut p w c i ∧
    (available p w f c i≠true →
      (f i:Rat)*drop c (p.ends i).1 (p.ends i).2 = edgeOut p w c i) := by
  obtain ⟨n,u⟩ := legal i m
  have lo := Rat.intCast_le_intCast.mpr n
  have hi := Rat.intCast_le_intCast.mpr u
  rw [Rat.intCast_neg,Rat.intCast_natCast] at lo
  rw [Rat.intCast_natCast] at hi
  have stop1 (h : ¬ f i < w i) : (f i:Rat)=(w i:Rat) := by
    rw [←Rat.intCast_natCast,show f i=(w i:Int) by omega]
  have stop2 (h : ¬ -(w i:Int) < f i) : (f i:Rat)= -(w i:Rat) := by
    rw [show f i= -(w i:Int) by omega,Rat.intCast_neg,Rat.intCast_natCast]
  cases e : c (p.ends i).1 <;> cases k : c (p.ends i).2 <;>
    simp [drop,bit,edgeOut,chooseOn,cross,cents,available,e,k] <;> grind

theorem underneath (h : fits p l w a b f amount) {c : Mask V} (u : separates a b c) :
    (amount:Rat) ≤ Cut.cost p l (cents w) c := by
  have r := h.2 c
  simp [drop,bit,u.1,u.2] at r
  have z : net p l f c=(amount:Rat) := by grind
  rw [←z]
  exact sumOn_mono l (fun i m => (signed_cut m h.1 p c).1)

theorem meets_capacity (h : fits p l w a b f amount) {c : Mask V} (u : separates a b c)
    (locked : ∀ i ∈ l, available p w f c i ≠ true) :
    (amount:Rat)=Cut.cost p l (cents w) c := by
  have r := h.2 c
  simp [drop,bit,u.1,u.2] at r
  have z : net p l f c=(amount:Rat) := by grind
  rw [←z]
  exact sumOn_congr l (fun i m => (signed_cut m h.1 p c).2 (locked i m))

structure Maximum (p : Instance V E) (l : List E) (w : E → Nat)
    (a b : V) (f : Current E) (value : Nat) (c : Mask V) : Prop where
  valid : fits p l w a b f value
  sides : separates a b c
  equality : (value:Rat)=Cut.cost p l (cents w) c

theorem Maximum.minimum {s : Mask V} (h : Maximum p l w a b f amount s)
    (c : Mask V) (side : separates a b c) : Cut.cost p l (cents w) s ≤ Cut.cost p l (cents w) c := by
  rw [←h.equality]
  exact underneath h.valid side

end OnlineRTSP.Flow
