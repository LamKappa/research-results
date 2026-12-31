import RP.SF167.OneConflict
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


variable [Fintype J]

theorem chain_grid (dev : Device V I J) (a : I → Pouch D) (b : ℚ) (hq : Ruler g q) :
    ∃ n : ℕ,0 < n ∧ ∀ x y S c, ChainBid g a dev q b x y S c → ∃ k : ℕ,(k:ℚ)=n*c := by
  let X := (univ : Finset (V × V)).image fun z => q z.1 z.2
  let Y := (univ : Finset J).image fun j => (dev.info j).price
  obtain ⟨n,hn,h⟩ := Convey.scale_integer (X ∪ Y)
  have hq' (x y : V) := h (q x y)
    (mem_union_left _ (mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩)) (hq.nn x y)
  refine ⟨n,hn,?_⟩
  intro x y S c hs
  induction hs with
  | direct => exact hq' ..
  | @cons x y z w S T c d _ hu _ _ ih =>
    obtain ⟨i,hi⟩ := hq' x y
    obtain ⟨j,hj⟩ := h c (mem_union_right _ (mem_image.mpr (by
      obtain ⟨t,ht⟩ := hu.exactFee
      exact ⟨t,mem_univ _,ht⟩))) hu.cost
    obtain ⟨k,hk⟩ := ih
    exact ⟨i+j+k,by rw [Nat.cast_add,Nat.cast_add,hi,hj,hk,mul_add,mul_add]⟩

def lowest (g : Net V E D) (a : I → Pouch D) (dev : Device V I J)
    (q : V → V → ℚ) (b : ℚ) (x y : V) (c : ℚ) :=
  (∃ A,ChainBid g a dev q b x y A c) ∧
   ∀ A d,ChainBid g a dev q b x y A d → c ≤ d

theorem lowest_exists (a : I → Pouch D) (dev : Device V I J) (b : ℚ)
    (hq : Ruler g q) (hw : g.walk univ x y) : ∃ c, lowest g a dev q b x y c := by
  obtain ⟨n,hn,hs⟩ := chain_grid dev a b hq
  let R (k : ℕ) := ∃ A c,ChainBid g a dev q b x y A c ∧ (k:ℚ)=n*c
  have hex : ∃ k,R k := by
    obtain ⟨k,hk⟩ := hs _ _ _ _ (.direct hw)
    exact ⟨k,_,_,.direct hw,hk⟩
  obtain ⟨A,c,hc,hk⟩ := Nat.find_spec hex
  refine ⟨c,⟨A,hc⟩,?_⟩
  intro B d hd
  obtain ⟨k,he⟩ := hs _ _ _ _ hd
  have hle : (Nat.find hex:ℚ) ≤ k := Nat.cast_le.mpr (Nat.find_min' hex ⟨B,d,hd,he⟩)
  rw [hk,he] at hle
  exact le_of_mul_le_mul_left hle (by exact_mod_cast hn)

def lowestCost (a : I → Pouch D) (dev : Device V I J) (b : ℚ)
    (hq : Ruler g q) (x y : V) :=
  if hw : g.walk univ x y then (lowest_exists a dev b hq hw).choose else 0

theorem cost_low (a : I → Pouch D) (dev : Device V I J) (b : ℚ)
    (hq : Ruler g q) (hw : g.walk univ x y) :
    lowest g a dev q b x y (lowestCost a dev b hq x y) := by
  rw [lowestCost,dite_eq_left hw]
  exact (lowest_exists a dev b hq hw).choose_spec

theorem BidsAt.floor (h : BidsAt g a dev q b x y A c) (hq : Ruler g q) :
    lowestCost a dev b hq x y ≤ c := by
  obtain ⟨_,he,h⟩ := h
  exact ((cost_low a dev b hq h.link).2 _ _ h).trans he

end
end R67.Parcel
