import RP.SF165.Supply.Arcs
import RP.SF167.TokenUnits

/-! Joint price comparison on all feasible private view choices.
The triangle estimate uses the public normal tip at a repeated ID.
Adapted from R67 Ruler through WireCharge. -/

/- Ruler -/
namespace R65.Supply.Sale
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open R67.Parcel (Note Device Memory Path Surcharge Spaced allKeys Spec device table_eq table_le)
open scoped Classical
open R67.Parcel (price_cons key_absent Supplied)
variable {V E D I J : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {R L S K A B T : Finset I}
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

def baseRoom (g : Net V E D) (a : I → Menu D) (b : ℚ) (x y : V) (T : Finset I) :=
  (∀ i ∈ T, Link g x (entry g a i none) b) ∧ ∀ i ∈ T, Link g (entry g a i none) y b

omit [Fintype V] [DecidableEq V] [DecidableEq I] [Fintype E] in
theorem room.base (hr : room g a b x y A) : baseRoom g a b x y A :=
  ⟨fun i hi => hr.1 _ hi _ (a i).normal, fun i hi => hr.2 _ hi _ (a i).normal⟩

structure Lane (g : Net V E D) (a : I → Menu D) (dev : Device V I J)
    (b : ℚ) (x y : V) (A : Finset I) (c : ℚ) : Prop where
  nonempty : A.Nonempty
  near : baseRoom g a b x y A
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
end R65.Supply.Sale

/- TraceLine -/
namespace R65.Supply.Sale
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open R67.Parcel (Note Device Memory Path Surcharge Spaced allKeys Spec device table_eq table_le)
open scoped Classical
open R67.Parcel (price_cons key_absent Supplied)
variable {V E D I J : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {R L S K A B T : Finset I}
    {x y z v w e f : V} {i : I} {j : J}
    {u tax : I → ℚ} {b c h r s t d : ℚ} {m n k : ℕ}
    {X Y W : Finset V} [Fintype E]
    {q q' : V → V → ℚ} {dev : Device V I J}
open Net.Band


inductive ChainBid (g : Net V E D) (a : I → Menu D) (dev : Device V I J)
    (q : V → V → ℚ) (b : ℚ) : V → V → Finset I → ℚ → Prop
  | direct {x y : V} (h : g.walk univ x y) : ChainBid g a dev q b x y ∅ (q x y)
  | cons {x y z w : V} {A T : Finset I} {c d : ℚ}
      (h : g.walk univ x y) (unit : Lane g a dev b y z A c) (hd : Disjoint A T)
      (tail : ChainBid g a dev q b z w T d) : ChainBid g a dev q b x w (A ∪ T) (q x y+c+d)

def BidsAt (g : Net V E D) (a : I → Menu D) (dev : Device V I J)
    (q : V → V → ℚ) (b : ℚ) (x y : V) (A : Finset I) (c : ℚ) :=
  ∃ d ≤ c,ChainBid g a dev q b x y A d

theorem ChainBid.nonnegative (l : ChainBid g a dev q b x y A c) (hq : Ruler g q) : 0 ≤ c := by
  induction l with
  | direct => exact hq.nn ..
  | cons _ he _ _ ih => exact add_nonneg (add_nonneg (hq.nn ..) he.cost) ih

omit [Fintype V] [DecidableEq V] in
theorem ChainBid.link (l : ChainBid g a dev q b x y A c) : g.walk univ x y := by
  induction l with
  | direct he => exact he
  | cons h he _ _ ih => exact g.walk_trans h (g.walk_trans he.link ih)

omit [Fintype V] [DecidableEq V] in
theorem ChainBid.up (l : ChainBid g a dev q b x y A c) (hle : c ≤ d) :
    BidsAt g a dev q b x y A d := ⟨c,hle,l⟩
omit [Fintype V] [DecidableEq V] in
theorem BidsAt.more (l : BidsAt g a dev q b x y A c) (hle : c ≤ d) :
    BidsAt g a dev q b x y A d := l.elim fun _ h => ⟨_,h.1.trans hle,h.2⟩

theorem ChainBid.start (l : ChainBid g a dev q b y z A c) (hq : Ruler g q)
    (h : g.walk univ x y) : BidsAt g a dev q b x z A (q x y+c) := by
  cases l with
  | direct h' => exact (ChainBid.direct (g.walk_trans h h')).up (hq.triangle h h')
  | cons h' hu hd r =>
    exact (ChainBid.cons (g.walk_trans h h') hu hd r).up (by linarith only [hq.triangle h h'])

theorem ChainBid.glue (l : ChainBid g a dev q b x y A c)
    (r : ChainBid g a dev q b y z T d) (hq : Ruler g q) (hd : Disjoint A T) :
    BidsAt g a dev q b x z (A ∪ T) (c+d) := by
  induction l with
  | direct h => rw [empty_union]; exact r.start hq h
  | cons h hu hg _ ih =>
    obtain ⟨h1,h2⟩ := disjoint_union_left.mp hd
    obtain ⟨_,he,h0⟩ := ih r h2
    rw [union_assoc]
    exact (ChainBid.cons h hu (disjoint_union_right.mpr ⟨hg,h1⟩) h0).up
      (by linarith only [he])

theorem Lane.show_bid (l : Lane g a dev b x y A c) (hq : Ruler g q) :
    ChainBid g a dev q b x y A c := by
  have h := ChainBid.cons (g.walk_self univ x) l (disjoint_empty_right _)
    (ChainBid.direct (q:=q) (g.walk_self univ y))
  simpa only [union_empty,hq.free,zero_add,add_zero] using h

theorem ChainBid.flip (l : ChainBid g a dev q b x y A c) (hq : Ruler g q) :
    BidsAt g a dev q b y x A c := by
  induction l with
  | direct h => exact (ChainBid.direct (g.walk_symm h)).up (hq.swap h).ge
  | @cons x y z v H T c t h hu hd r ih =>
    obtain ⟨s,hs,hh⟩ := ih
    obtain ⟨d,he,he'⟩ := hh.glue (hu.flip.show_bid hq) hq hd.symm
    rw [union_comm] at he'
    obtain ⟨m,hm,hm'⟩ := he'.glue (ChainBid.direct (g.walk_symm h)) hq (disjoint_empty_right _)
    rw [union_empty] at hm'
    exact hm'.up (by linarith only [hs,he,hm,hq.swap h])

end
end R65.Supply.Sale

/- OneConflict -/
namespace R65.Supply.Sale
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open R67.Parcel (Note Device Memory Path Surcharge Spaced allKeys Spec device table_eq table_le)
open scoped Classical
open R67.Parcel (price_cons key_absent Supplied)
variable {V E D I J : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {R L S K A B T : Finset I}
    {x y z v w e f : V} {i : I} {j : J}
    {u tax : I → ℚ} {b c h r s t d : ℚ} {m n k : ℕ}
    {X Y W : Finset V} [Fintype E]
    {q q' : V → V → ℚ} {dev : Device V I J}
open Net.Band


/-- Jump from a common genuine endpoint to the exit of its right-hand cell.
All its direct requests disappear together. -/
theorem ChainBid.landing (r : ChainBid g a dev q b y z T d)
    (hq : Ruler g q) (hx : Link g x (g.ask ((a i).main center)).1 b) (hi : i ∈ T) :
    ∃ K ⊆ T,BidsAt g a dev q b x z K (2*b+d) := by
  induction r with
  | direct => exact (notMem_empty _ hi).elim
  | @cons v w e z S U c t h hu _ l ih =>
    have hp := add_nonneg (hq.nn v w) hu.cost
    by_cases hs : i ∈ S
    · have hv := hx.compose (hu.near.2 i hs)
      exact ⟨U,subset_union_right,(l.start hq hv.reachable).more
        (by linarith only [hp,hq.buy hv])⟩
    obtain ⟨K,hK,hr⟩ := ih ((mem_union.mp hi).resolve_left hs)
    exact ⟨K,hK.trans subset_union_right,hr.more (by linarith only [hp])⟩

/-- Crossing names can be cleared for a cost independent of their number.
Even when endpoints are not adjacent, a real shared left terminal suffices. -/
theorem ChainBid.splice (l : ChainBid g a dev q b x y A c)
    (r : ChainBid g a dev q b w z T d) (hq : Ruler g q)
    (hd : ¬Disjoint A T) :
    ∃ K ⊆ A ∪ T,BidsAt g a dev q b x z K (c+d+2*b) := by
  induction l with
  | direct => exact (hd (disjoint_empty_left _)).elim
  | @cons x y v w' S U c' t h hu hsep tail ih =>
    by_cases hs : Disjoint S T
    · obtain ⟨K,hK,a',he,hr⟩ := ih (fun h => hd (disjoint_union_left.mpr ⟨hs,h⟩))
      have hse := (disjoint_union_right.mpr ⟨hsep,hs⟩).mono_right hK
      exact ⟨S ∪ K,by rw [union_assoc];exact union_subset_union (Subset.refl _) hK,
        (ChainBid.cons h hu hse hr).up (by linarith only [he])⟩
    obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp hs
    obtain ⟨K,hK,c₀,h₀,hv⟩ := r.landing hq (hu.near.1 i hi) hj
    exact ⟨K,hK.trans subset_union_right,
      (hv.start hq h).more (by linarith only [h₀,hu.cost,tail.nonnegative hq])⟩

theorem ChainBid.merge (l : ChainBid g a dev q b x y A c)
    (r : ChainBid g a dev q b y z T d) (hq : Ruler g q) (hb : 0 ≤ b) :
    ∃ K,BidsAt g a dev q b x z K (c+d+2*b) := by
  by_cases hd : Disjoint A T
  · exact ⟨_,(l.glue r hq hd).more (le_add_of_nonneg_right (by positivity))⟩
  obtain ⟨K,_,h⟩ := l.splice r hq hd
  exact ⟨K,h⟩

end
end R65.Supply.Sale

/- CleanValue -/
namespace R65.Supply.Sale
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open R67.Parcel (Note Device Memory Path Surcharge Spaced allKeys Spec device table_eq table_le)
open scoped Classical
open R67.Parcel (price_cons key_absent Supplied)
variable {V E D I J : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {R L S K A B T : Finset I}
    {x y z v w e f : V} {i : I} {j : J}
    {u tax : I → ℚ} {b c h r s t d : ℚ} {m n k : ℕ}
    {X Y W : Finset V} [Fintype E]
    {q q' : V → V → ℚ} {dev : Device V I J}
open Net.Band


variable [Fintype J]

theorem chain_grid (dev : Device V I J) (a : I → Menu D) (b : ℚ) (hq : Ruler g q) :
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

def lowest (g : Net V E D) (a : I → Menu D) (dev : Device V I J)
    (q : V → V → ℚ) (b : ℚ) (x y : V) (c : ℚ) :=
  (∃ A,ChainBid g a dev q b x y A c) ∧
   ∀ A d,ChainBid g a dev q b x y A d → c ≤ d

theorem lowest_exists (a : I → Menu D) (dev : Device V I J) (b : ℚ)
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

def lowestCost (a : I → Menu D) (dev : Device V I J) (b : ℚ)
    (hq : Ruler g q) (x y : V) :=
  if hw : g.walk univ x y then (lowest_exists a dev b hq hw).choose else 0

theorem cost_low (a : I → Menu D) (dev : Device V I J) (b : ℚ)
    (hq : Ruler g q) (hw : g.walk univ x y) :
    lowest g a dev q b x y (lowestCost a dev b hq x y) := by
  rw [lowestCost,dite_eq_left hw]
  exact (lowest_exists a dev b hq hw).choose_spec

theorem BidsAt.floor (h : BidsAt g a dev q b x y A c) (hq : Ruler g q) :
    lowestCost a dev b hq x y ≤ c := by
  obtain ⟨_,he,h⟩ := h
  exact ((cost_low a dev b hq h.link).2 _ _ h).trans he

end
end R65.Supply.Sale

/- CleanMetric -/
namespace R65.Supply.Sale
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open R67.Parcel (Note Device Memory Path Surcharge Spaced allKeys Spec device table_eq table_le)
open scoped Classical
open R67.Parcel (price_cons key_absent Supplied)
variable {V E D I J : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {R L S K A B T : Finset I}
    {x y z v w e f : V} {i : I} {j : J}
    {u tax : I → ℚ} {b c h r s t d : ℚ} {m n k : ℕ}
    {X Y W : Finset V} [Fintype E]
    {q q' : V → V → ℚ} {dev : Device V I J}
open Net.Band


variable [Fintype J]

def extendedPrice (a : I → Menu D) (dev : Device V I J) (b : ℚ)
    (hq : Ruler g q) (x y : V) :=
  min (groundPrice g x y) (lowestCost a dev b hq x y+4*b)

theorem ordinary_leg (a : I → Menu D) (dev : Device V I J) (b : ℚ) (hq : Ruler g q)
    (hx : g.walk univ x y) : lowestCost a dev b hq x y ≤ q x y :=
  (cost_low a dev b hq hx).2 _ _ (.direct hx)

theorem lowest_swap (a : I → Menu D) (dev : Device V I J) (b : ℚ)
    (hq : Ruler g q) (hw : g.walk univ x y) :
    lowestCost a dev b hq x y=lowestCost a dev b hq y x := by
  obtain ⟨_,h₁⟩ := (cost_low a dev b hq hw).1
  obtain ⟨_,h₂⟩ := (cost_low a dev b hq (g.walk_symm hw)).1
  exact le_antisymm ((h₂.flip hq).floor hq) ((h₁.flip hq).floor hq)

theorem extend_triangle (a : I → Menu D) (dev : Device V I J) (hb : 0 ≤ b)
    (hq : Ruler g q) (hx : g.walk univ x y) (hy : g.walk univ y z) :
    extendedPrice a dev b hq x z ≤ extendedPrice a dev b hq x y + extendedPrice a dev b hq y z := by
  obtain ⟨_,h₁⟩ := (cost_low a dev b hq hx).1
  obtain ⟨_,h₂⟩ := (cost_low a dev b hq hy).1
  have h3 := (ChainBid.glue (.direct hx) h₂ hq (disjoint_empty_left _)).floor hq
  have h4 := (h₁.glue (.direct hy) hq (disjoint_empty_right _)).floor hq
  obtain ⟨_,h5⟩ := h₁.merge h₂ hq hb
  have h6 := h5.floor hq
  simp only [extendedPrice,groundPrice,hx,hy,g.walk_trans hx hy,ite_true]
  by_cases left : direct g x y ≤ lowestCost a dev b hq x y + 4*b
  · rw [min_eq_left left]
    by_cases right : direct g y z ≤ lowestCost a dev b hq y z + 4*b
    · rw [min_eq_left right]
      exact (min_le_left ..).trans (direct_tri hx hy)
    rw [min_eq_right (le_of_not_ge right)]
    exact (min_le_right ..).trans (by linarith only [h3,hq.le hx])
  rw [min_eq_right (le_of_not_ge left)]
  by_cases right : direct g y z ≤ lowestCost a dev b hq y z + 4*b
  · rw [min_eq_left right]
    exact (min_le_right ..).trans (by linarith only [h4,hq.le hy])
  rw [min_eq_right (le_of_not_ge right)]
  exact (min_le_right ..).trans (by linarith only [h6,hb])

theorem extended_ok (a : I → Menu D) (dev : Device V I J) (hb : 0 ≤ b)
    (hq : Ruler g q) : Ruler g (extendedPrice a dev b hq) := by
  have h0 (u v : V) : 0 ≤ lowestCost a dev b hq u v := by
    by_cases hw : g.walk univ u v
    · obtain ⟨_,h⟩ := (cost_low a dev b hq hw).1
      exact h.nonnegative hq
    rw [lowestCost,dite_eq_right hw]
  have h1 (u v) : 0 ≤ extendedPrice a dev b hq u v :=
    le_min ((ruler_start g).nn _ _) (add_nonneg (h0 u v) (by positivity))
  refine ⟨h1,fun x => le_antisymm ((min_le_left ..).trans_eq ((ruler_start g).free x))
    (h1 x x),?_,fun h h' => extend_triangle a dev hb hq h h',?_⟩
  · intro x y hw
    rw [extendedPrice,extendedPrice,(ruler_start g).swap hw,lowest_swap _ _ _ hq hw]
  intro x y hw
  exact (min_le_left ..).trans ((ruler_start g).le hw)

end
end R65.Supply.Sale

/- ChainTable -/
namespace R65.Supply.Sale
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open R67.Parcel (Note Device Memory Path Surcharge Spaced allKeys Spec device table_eq table_le)
open scoped Classical
open R67.Parcel (price_cons key_absent Supplied)
variable {V E D I J : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {R L S K A B T : Finset I}
    {x y z v w e f : V} {i : I} {j : J}
    {u tax : I → ℚ} {b c h r s t d : ℚ} {m n k : ℕ}
    {X Y W : Finset V} [Fintype E]
    {q q' : V → V → ℚ} {dev : Device V I J}
open Net.Band


structure Speaks (g : Net V E D) (dev : Device V I J) (S : Finset I)
    (q : V → V → ℚ) : Prop where
  mentioned : ∀ j,(dev.info j).keys ⊆ S
  blank : ∀ x y,g.walk univ x y → Install dev x y ∅ (q x y)

def Drawn (dev : Device V I J) (x y : V) (A : Finset I) (c : ℚ) (n : ℕ) :=
  ∃ l, Path dev x y l ∧ allKeys (l.map dev.info)=A ∧
    (l.map dev.info).Pairwise (fun a b => Disjoint a.keys b.keys) ∧
    l.length ≤ n ∧ dev.fee l ≤ c

omit [Fintype V] [DecidableEq V] in
theorem Install.head (hc : Install dev x y A c) (ht : Drawn dev y z T d n)
    (hd : Disjoint A T) : Drawn dev x z (A ∪ T) (c+d) (n+1) := by
  obtain ⟨j,hx,hy,hk,hp⟩ := hc.place
  obtain ⟨l,hl,he,hs,h₁,h₂⟩ := ht
  refine ⟨j::l,.leg hx (hy.symm ▸ hl),?_,?_,Nat.succ_le_succ h₁,?_⟩
  · rw [List.map_cons,allKeys,hk,he]
  · rw [List.map_cons,List.pairwise_cons,hk]
    exact ⟨key_absent (he.symm ▸ hd),hs⟩
  rw [Device.fee,List.map_cons,price_cons]
  exact add_le_add hp h₂

omit [Fintype V] [DecidableEq V] in
theorem Install.one (hc : Install dev x y A c) : Drawn dev x y A c 1 := by
  have ht : Drawn dev y y ∅ 0 0 := ⟨[],.stay _,rfl,by simp,le_rfl,le_rfl⟩
  simpa only [union_empty,add_zero] using hc.head ht (disjoint_empty_right _)

omit [Fintype V] [DecidableEq V] in
theorem ChainBid.write (l : ChainBid g a dev q b x y A c) (hs : Speaks g dev S q) :
    A ⊆ S ∧ Drawn dev x y A c (2*A.card+1) := by
  induction l with
  | direct hw =>
    refine ⟨empty_subset _,?_⟩
    simpa using (hs.blank _ _ hw).one
  | @cons x y z w K T c t hw hl hd _ ih =>
    obtain ⟨j,_,_,he,_⟩ := hl.forward.place
    have hk := he ▸ hs.mentioned j
    have hx := (hs.blank _ _ hw).head (hl.forward.head ih.2 hd) (disjoint_empty_left _)
    rw [empty_union,←add_assoc] at hx
    obtain ⟨l,h₁,h₂,h₃,h₄,h₅⟩ := hx
    refine ⟨union_subset hk ih.1,l,h₁,h₂,h₃,?_,h₅⟩
    rw [card_union_of_disjoint hd]
    have := card_pos.mpr hl.nonempty
    omega

variable [Fintype J]
theorem Speaks.bound (s : Speaks g dev S q) (a : I → Menu D) (m : ℕ)
    (hq : Ruler g q) (b : ℚ) (hh : g.walk univ x y) :
    dev.table m (2*S.card+1) x y ≤ lowestCost a dev b hq x y := by
  obtain ⟨_,h⟩ := (cost_low a dev b hq hh).1
  obtain ⟨hs,l,h₁,_,h₂,h₃,h₄⟩ := h.write s
  have := card_le_card hs
  exact (table_le m h₁ h₂ (by omega)).trans h₄

theorem Speaks.mapped (s : Speaks g dev S q) (a : I → Menu D) (m : ℕ)
    (hq : Ruler g q) (b : ℚ) (hh : g.walk univ x y) :
    jointPrice g (dev.table m (2*S.card+1)) (4*b) x y ≤ extendedPrice a dev b hq x y := by
  rw [jointPrice,extendedPrice,groundPrice,ite_eq_left hh]
  exact min_le_min le_rfl (add_le_add (s.bound a m hq b hh) le_rfl)

end
end R65.Supply.Sale

/- LinearCharge -/
namespace R65.Supply.Sale
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open R67.Parcel (Note Device Memory Path Surcharge Spaced allKeys Spec device table_eq table_le)
open scoped Classical
open R67.Parcel (price_cons key_absent Supplied)
variable {V E D I J : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {R L S K A B T : Finset I}
    {x y z v w e f : V} {i : I} {j : J}
    {u tax : I → ℚ} {b c h r s t d : ℚ} {m n k : ℕ}
    {X Y W : Finset V} [Fintype E]
    {q q' : V → V → ℚ} {dev : Device V I J}
open Net.Band

variable {W₁ W₂ W₃ : Finset (V × V)} {z₀ : V × V} {h₀ : Ruler g q}


def projected (q : V → V → ℚ) (z : V × V) := q z.1 z.2
def expense (q : V → V → ℚ) (W : Finset (V × V)) := ∑ e ∈ W,projected q e

def Ruler.net (h₀ : Ruler g q) : Net V (V × V) D :=
  { g.jobGraph with cost := projected q, nn := fun z => h₀.nn z.1 z.2 }

theorem Ruler.step (h₀ : Ruler g q) (hs : Supplied g univ W₁)
    (he : h₀.net.StepEdge W₁ z₀ x y) :
    g.walk univ x y ∧ h₀.net.cost z₀=q x y := by
  rcases he with ⟨h,h'|h'⟩
  · change z₀=(x,y) at h';subst z₀;exact ⟨hs _ h,rfl⟩
  · change z₀=(y,x) at h';subst z₀;exact ⟨g.walk_symm (hs _ h),h₀.swap (hs _ h)⟩

theorem Ruler.code (hq : Ruler g q) (hs : Supplied g univ W₁)
    (he : hq.net.RootCode W₁ x Y c) (hy : y ∈ Y) :
    g.walk univ x y ∧ q x y ≤ c := by
  induction he with
  | spot h =>
    rw [mem_singleton.mp (h hy)]
    exact ⟨g.walk_self ..,(hq.free _).le⟩
  | lift he _ ih =>
    obtain ⟨h1,h2⟩ := hq.step hs he
    obtain ⟨h3,h4⟩ := ih hy
    rw [h2]
    exact ⟨g.walk_trans h1 h3,(hq.triangle h1 h3).trans (add_le_add le_rfl h4)⟩
  | fork h1 h2 _ ih ik =>
    rcases mem_union.mp hy with h|h
    · exact ⟨(ih h).1,(ih h).2.trans (le_add_of_nonneg_right h2.real.price)⟩
    exact ⟨(ik h).1,(ik h).2.trans (le_add_of_nonneg_left h1.real.price)⟩

theorem Ruler.funded (hq : Ruler g q) (hs : Supplied g univ W₁)
    (hw : g.jobGraph.walk W₁ x y) :
    g.walk univ x y ∧ q x y ≤ expense q W₁ := by
  obtain ⟨_,he,h⟩ := Net.to_root (g:=hq.net) (S:={y}) (x:=x)
    (Subset.refl W₁) fun _ h => (mem_singleton.mp h).symm ▸ hw
  obtain ⟨hx,hc⟩ := hq.code hs h (mem_singleton_self _)
  exact ⟨hx,hc.trans he⟩

theorem Ruler.spend_one (_hq : Ruler g q) (hw : g.walk univ x y)
    (ha : ∀ x y,g.walk univ x y → q' x y ≤ q x y) : Wire g univ q' x {y} 1 (q x y) :=
  (Wire.single hw).relax (Subset.refl _) le_rfl (ha _ _ hw)

end
end R65.Supply.Sale

/- WireCharge -/
namespace R65.Supply.Sale
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open R67.Parcel (Note Device Memory Path Surcharge Spaced allKeys Spec device table_eq table_le)
open scoped Classical
open R67.Parcel (price_cons key_absent Supplied)
variable {V E D I J : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {R L S K A B T : Finset I}
    {x y z v w e f : V} {i : I} {j : J}
    {u tax : I → ℚ} {b c h r s t d : ℚ} {m n k : ℕ}
    {X Y W : Finset V} [Fintype E]
    {q q' : V → V → ℚ} {dev : Device V I J}
open Net.Band

variable {W₁ W₂ W₃ : Finset (V × V)} {z₀ : V × V} {h₀ : Ruler g q}


theorem Ruler.wire (hq : Ruler g q) (hs : Supplied g univ W₁)
    (ha : ∀ x y,g.walk univ x y → q' x y ≤ q x y)
    (he : hq.net.RootCode W₁ x Y c) (hw : g.walk univ z x) :
    Wire g univ q' z Y (2*Y.card-1) (q z x+c) := by
  induction he generalizing z with
  | @spot x X hm =>
    rcases X.eq_empty_or_nonempty with h|h
    · subst X
      exact (Wire.zero _ _ _ _ ∅ (empty_subset _)).relax (Subset.refl _) (Nat.zero_le _)
        (by rw [add_zero];exact hq.nn ..)
    exact (hq.spend_one hw ha).relax hm (by have := card_pos.mpr h;omega) (by simp)
  | @lift x y i S c he _ ih =>
    obtain ⟨h1,h2⟩ := hq.step hs he
    rw [h2]
    exact (ih (g.walk_trans hw h1)).relax (Subset.refl _) le_rfl (by
      linarith only [hq.triangle hw h1])
  | @fork x S T c d h₁ h₂ hd ih ik =>
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,empty_union]
      exact (ik hw).relax (Subset.refl _) le_rfl (by linarith only [h₁.real.price])
    rcases T.eq_empty_or_nonempty with e|e
    · rw [e,union_empty]
      exact (ih hw).relax (Subset.refl _) le_rfl (by linarith only [h₂.real.price])
    have hl := ih (g.walk_self _ x)
    have hr := ik (g.walk_self _ x)
    have he := (hq.spend_one hw ha).splice (hl.both hr) (mem_singleton_self x)
    refine he.relax subset_union_right ?_ ?_
    · rw [card_union_of_disjoint hd]
      have := card_pos.mpr h
      have := card_pos.mpr e
      omega
    simp [hq.free]

theorem Ruler.connected (hq : Ruler g q) (hs : Supplied g univ W₁)
    (ha : ∀ x y,g.walk univ x y → q' x y ≤ q x y)
    (he : ∀ y ∈ Y, g.jobGraph.walk W₁ x y) :
    Wire g univ q' x Y (2*Y.card-1) (expense q W₁) := by
  obtain ⟨c,hc,h⟩ := Net.to_root (g:=hq.net) (S:=Y) (x:=x) (Subset.refl W₁) he
  exact (hq.wire hs ha h (g.walk_self _ x)).relax (Subset.refl _) le_rfl
    (by rw [hq.free,zero_add];exact hc)

theorem Ruler.nonnegative (hq : Ruler g q) (W : Finset (V × V)) : 0 ≤ expense q W :=
  hq.net.bill_nn _

theorem Ruler.reduce (hq : Ruler g q) (hs : W₁ ⊆ W₂) :
    expense q W₁ ≤ expense q W₂ := hq.net.bill_mono hs

theorem Ruler.combine (hq : Ruler g q) (W₁ W₂ : Finset (V × V)) :
    expense q (W₁ ∪ W₂) ≤ expense q W₁+expense q W₂ := hq.net.union_le ..

theorem Ruler.family {ι : Type} (hq : Ruler g q) (S : Finset ι) (w : ι → Finset (V × V)) :
    expense q (S.biUnion w) ≤ ∑ i ∈ S,expense q (w i) := hq.net.bill_family S w

end
end R65.Supply.Sale
