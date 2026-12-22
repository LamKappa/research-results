import RP.SF167.SlimPath
import RP.SF167.DispatchedBook
namespace R67.Parcel.Dispatch
noncomputable section
open Finset
open scoped Classical
variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m n r α β κ f : ℕ}


structure Receipt (g : Net V E D) (a : I → Pouch D) (H : Finset V) where
  out : Prefix g a H
  ticks : ℕ

abbrev Action (g : Net V E D) (a : I → Pouch D) :=
  ∀ H : Finset V, Prefix g a H → Receipt g a H
abbrev Router (g : Net V E D) (a : I → Pouch D) := V → V → Action g a

variable {e d : Receipt g a H}

def Bound (P : Prefix g a H) (e : Receipt g a H) (L : Finset I) (κ f : ℕ) :=
  ∀ A ⊇ L, e.ticks + κ * potential e.out A ≤ f + κ * potential P A

theorem Bound.allow (h : Bound P e S κ f) (hs : S ⊆ T) (hf : f ≤ n) :
    Bound P e T κ n :=
  fun _ ha => (h _ (hs.trans ha)).trans (Nat.add_le_add_right hf _)

theorem Bound.simple (hs : Advance P e.out S x y) (hf : e.ticks ≤ f) (κ : ℕ) :
    Bound P e S κ f :=
  fun _ h => Nat.add_le_add hf (Nat.mul_le_mul_left κ (hs.mono h))

theorem Bound.next (h : Bound P e L κ f) (h' : Bound e.out d L κ n) :
    Bound P ⟨d.out,e.ticks+d.ticks⟩ L κ (f+n) := by
  intro A ha
  dsimp
  have := h A ha
  have := h' A ha
  omega

theorem Bound.up (h : Bound P e L κ f) (hs : Advance P e.out L x y) (hκ : κ ≤ β) :
    Bound P e L β f := by
  intro A ha
  have he := Nat.mul_le_mul_left (β-κ) (hs.mono ha)
  have hh := h _ ha
  have eq : β = κ+(β-κ) := by omega
  rw [eq,Nat.add_mul,Nat.add_mul]
  omega

theorem Bound.deeper (h : Bound P e L κ f)
    (hs : ∀ A ⊇ L, potential e.out A < potential P A) :
    Bound P ⟨e.out,e.ticks+1⟩ L (κ+f) 1 := by
  intro A ha
  have he := Nat.mul_le_mul_left f (Nat.succ_le_of_lt (hs A ha))
  rw [Nat.mul_succ] at he
  have hh := h _ ha
  dsimp
  rw [Nat.add_mul,Nat.add_mul]
  omega

def Offers (g : Net V E D) (a : I → Pouch D) (L : Finset I) (u : I → ℚ)
    (x y : V) (c k : ℚ) (κ f : ℕ) (act : Action g a) :=
  ∀ H (P : Prefix g a H), Pinned g H P.material x →
    let e := act H P
    Advance P e.out L x y ∧ charge u P e.out ≤ c+k*(1+joinsPaid P e.out) ∧ Bound P e L κ f

structure Delivers [Fintype E] (g : Net V E D) (a : I → Pouch D) (L : Finset I) (u : I → ℚ)
    (h : ℚ) (q : V → V → ℚ) (κ : ℕ) (act : Router g a) : Prop where
  desk : Desk g a u L h q
  use : ∀ x y, g.walk univ x y → Offers g a L u x y (q x y) h κ 1 (act x y)

def put (P : Prefix g a H) (F : Finset E) : Prefix g a H where
  material := P.material ∪ F
  claims := P.claims
  serve := fun _ hi j => g.lift_walk (P.serve _ hi j) subset_union_left
  hold := fun _ hi => (P.hold _ hi).push (g.walk_self _ _) subset_union_left

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem put_cost (P : Prefix g a H) (F : Finset E) (u : I → ℚ) :
    charge u P (put P F) ≤ p*g.bill F := by
  dsimp only [charge,debit,put]
  linarith only [mul_le_mul_of_nonneg_left (g.union_le P.material F) p_pos.le]

omit [Fintype V] [DecidableEq V] in
theorem put_ok (hw : g.walk (P.material ∪ F) x y) (S : Finset I) :
    Advance P (put P F) S x y :=
  ⟨subset_union_left,Subset.refl _,subset_union_left,hw⟩
end
end R67.Parcel.Dispatch
