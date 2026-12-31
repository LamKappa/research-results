import RP.SF167.PortLadder
import RP.SF167.TokenUnits
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical
variable {V E D I J : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {R L S K A B T : Finset I}
    {x y z v w e f : V} {i : I} {j : J}
    {u tax : I → ℚ} {b c h r s t d : ℚ} {m n k : ℕ}
    {X Y W : Finset V} [Fintype E]
    {q q' : V → V → ℚ} {dev : Device V I J}
open Net.Band


/-- The function used for billing can majorize the actual wire prices.
Unreachable pairs are never purchased. -/
structure Ruler (g : Net V E D) (q : V → V → ℚ) : Prop where
  nn : ∀ x y,0 ≤ q x y
  free : ∀ x,q x x=0
  swap : ∀ {x y},g.walk univ x y → q x y=q y x
  triangle : ∀ {x y z},g.walk univ x y → g.walk univ y z →
     q x z ≤ q x y+q y z
  le : ∀ {x y},g.walk univ x y → q x y ≤ direct g x y

theorem direct_zero (g : Net V E D) (x : V) : direct g x x=0 :=
  le_antisymm (direct_le ⟨∅,g.walk_self ..,by simp⟩) (direct_link (g.walk_self _ _)).nn

theorem direct_swap (h : g.walk univ x y) : direct g x y=direct g y x :=
  le_antisymm (direct_le (direct_link (g.walk_symm h)).symm) (direct_le (direct_link h).symm)

theorem direct_tri (h : g.walk univ x y) (k : g.walk univ y z) :
    direct g x z ≤ direct g x y+direct g y z := direct_le ((direct_link h).compose (direct_link k))

def groundPrice (g : Net V E D) (x y : V) :=
  if g.walk univ x y then direct g x y else 0

theorem ruler_start (g : Net V E D) : Ruler g (groundPrice g) := by
  constructor
  · intro x y;unfold groundPrice;split
    next he => exact (direct_link he).nn
    exact le_rfl
  · intro x;rw [groundPrice,ite_eq_left (g.walk_self ..),direct_zero]
  · intro x y h;rw [groundPrice,groundPrice,ite_eq_left h,ite_eq_left (g.walk_symm h),
      direct_swap h]
  · intro x y z h k
    rw [groundPrice,groundPrice,groundPrice,ite_eq_left h,ite_eq_left k,
      ite_eq_left (g.walk_trans h k)]
    exact direct_tri h k
  · intro _ _ h;rw [groundPrice,ite_eq_left h]

theorem Ruler.buy (w : Ruler g q) (h : Link g x y t) : q x y ≤ t :=
  (w.le h.reachable).trans (direct_le h)

structure Install (dev : Device V I J) (x y : V) (A : Finset I) (c : ℚ) : Prop where
  place : ∃ j,dev.src j=x ∧ dev.dst j=y ∧ (dev.info j).keys=A ∧ (dev.info j).price ≤ c

structure Lane (g : Net V E D) (a : I → Pouch D) (dev : Device V I J)
    (b : ℚ) (x y : V) (A : Finset I) (c : ℚ) : Prop where
  nonempty : A.Nonempty
  near : room g a b x y A
  cost : 0 ≤ c
  exactFee : ∃ j,(dev.info j).price=c
  forward : Install dev x y A c
  backward : Install dev y x A c

omit [Fintype V] [DecidableEq V] [DecidableEq I] [Fintype E] in
theorem Lane.flip (l : Lane g a dev b x y A c) : Lane g a dev b y x A c :=
  ⟨l.nonempty,⟨fun _ hi => (l.near.2 _ hi).symm,fun _ hi => (l.near.1 _ hi).symm⟩,
    l.cost,l.exactFee,l.backward,l.forward⟩

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem Lane.link (l : Lane g a dev b x y A c) : g.walk univ x y := by
  obtain ⟨i,hi⟩ := l.nonempty
  exact ((l.near.1 i hi).compose (l.near.2 i hi)).reachable

end
end R67.Parcel
