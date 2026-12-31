import RP.SF165.Supply.Search
import RP.SF167.SaleTime

/-! A common denominator includes every single-name shortfall.
Consequently a wave adds bounded primitive complexity even with the
diameter-adjusted C16 radius. -/

/- TimeFlatPrice -/
namespace R65.Supply.Road
open Finset
open Tempo (Scale Chart trail trail_length trail_closed views containsView newView through)
open R67 hiding Net Width Pouch center packSize prec Menu Setup Stamp
open R67.Net (peak)
open R67.Parcel (Spec Device device Supplied)
open R67.Parcel.Dispatch (result)
open R65.Supply.Net (allowanceRate)
open R65.Supply.Sale R65.Supply.Sale.Bucket R65.Supply.Sale.Dispatch
variable {V E D T : Type} [Fintype V] [DecidableEq V] [QCode V]
    [Fintype E] [DecidableEq E] [DecidableEq T] [QCode T]
    {g : Net V E D} {f : T → Menu D}
    {X S L : Finset T} {Y U : T → ℚ} {q : V → V → ℚ}
    {C : Dial} {d : Chart} {m : Scale}


structure Inputs (d : Chart) (m : Scale) (g : Net V E D) (C : Dial)
    (f : T → Menu D) (Y U : T → ℚ) (X : Finset T) : Prop where
  direct : ∀ x y,d.accepts m (Sale.direct g x y)
  cap : ∀ t ∈ X,d.accepts m (4*(C.lamp.radius*Y t))
  rate : ∀ t ∈ X,d.accepts m (allowanceRate Y t)
  prize : ∀ t ∈ X,d.accepts m (U t)
  reduction : ∀ t ∈ X,d.accepts m ((f t).reduction)

omit [QCode V] [DecidableEq T] [QCode T] in
theorem Inputs.lift (h : Inputs d m g C f Y U X) (n : ℕ) :
    Inputs (d.grow n) m g C f Y U X :=
  ⟨fun _ _ => (h.direct _ _).raise _,fun _ hi => (h.cap _ hi).raise _,
    fun _ hi => (h.rate _ hi).raise _,fun _ hi => (h.prize _ hi).raise _,
    fun _ hi => (h.reduction _ hi).raise _⟩

omit [QCode V] [DecidableEq T] [QCode T] in
theorem Inputs.upper (h : Inputs d m g C f Y U X) (hl : L ⊆ X) :
    d.accepts m (Bucket.top C Y L) := by
  have he : peak Y L ∈ insert 0 (L.image Y) := max'_mem ..
  rcases mem_insert.mp he with he|he
  · rw [top,he,mul_zero,mul_zero]
    exact Chart.zero _ _
  obtain ⟨i,hi,hq⟩ := mem_image.mp he
  rw [top,← hq]
  exact h.cap _ (hl hi)

def units (C : Dial) := 2*lengthBound C+Bucket.space C+Bucket.space C+Bucket.space C
def sweepCost (C : Dial) (n : ℕ) := (2*n+1)*units C

set_option maxHeartbeats 800000 in
omit [QCode V] [DecidableEq T] [QCode T] in
theorem Inputs.oneLeg (h : Inputs d m g C f Y U X) (hl : L ⊆ X)
    (hq : ∀ x y,d.accepts m (q x y)) (x y : V) :
    d.covers m 2 (jointPrice g q (top C Y L) x y) := by
  rw [jointPrice]
  exact ((h.direct x y).one.more (by decide : 1≤2)).min ((hq x y).one.add (h.upper hl).one)

omit [QCode V] [QCode T] in
theorem Inputs.ticket (h : Inputs d m g C f Y U X) (hl : L ⊆ X) (hs : S ⊆ X)
    (hq : ∀ x y,d.accepts m (q x y))
    (z : ↥(primitive g f Y C L S q)) :
    d.covers m (units C)
      (((device (primitive g f Y C L S q) U (allowanceRate Y)).info z).price) := by
  obtain ⟨⟨x,y,Z,c⟩,hz⟩ := z
  obtain ⟨hh,hk,W,w,hw,_,rfl⟩ := in_pieces.mp hz
  have h₁ := Tempo.Road.plans (h.oneLeg hl hq) hw
  have h₂ := Chart.covers.total Z U (fun i hi => (h.prize i (hs (hh hi))).one)
  have h₃ := Chart.covers.total Z (allowanceRate Y) (fun i hi => (h.rate i (hs (hh hi))).one)
  have hs' (i) (hi : i ∈ Z) :
      d.covers m 1 ((f i).fee (Sale.selected g f W i)) := by
    cases Sale.selected g f W i with
    | none => exact Chart.covers.zero _ _ _
    | some => exact (h.reduction _ (hs (hh hi))).one
  have h₄ := Chart.covers.total _ _ hs'
  exact (((h₁.add h₄).sub h₂).add h₃).more (by unfold units;omega)

theorem Inputs.step (h : Inputs d m g C f Y U X) (hl : L ⊆ X) (hs : S ⊆ X)
    (hq : ∀ x y,d.accepts m (q x y)) (x y : V) :
    d.covers m (sweepCost C X.card) (nextQuote g f L S q Y U C x y) := by
  let a := device (primitive g f Y C L S q) U (allowanceRate Y)
  let path := result a (Bucket.window C) (2*S.card+1) x y
  have hv : d.covers m (path.length * units C) (a.fee path) := by
    unfold Device.fee R67.Parcel.price
    rw [List.map_map]
    exact Chart.covers.sumList _ _ fun z _ => h.ticket hl hs hq z
  have hp : path.length ≤ 2*S.card+1 := Tempo.Road.route_size _ _ _ _ _
  have hn := card_le_card hs
  simp only [nextQuote]
  rw [R67.Net.Band.Desk.square_eq (by simp)]
  exact hv.more (Nat.mul_le_mul_right _ (by omega : path.length≤2*X.card+1))

end R65.Supply.Road

/- TimeLineup -/
namespace R65.Supply.Road
open Finset
open Tempo (Scale Chart trail trail_length trail_closed views containsView newView through)
open R67 hiding Net Width Pouch center packSize prec Menu Setup Stamp
open R67.Net (peak)
open R67.Parcel (Spec Device device Supplied)
open R67.Parcel.Dispatch (result)
open R65.Supply.Net (allowanceRate)
open R65.Supply.Sale R65.Supply.Sale.Bucket R65.Supply.Sale.Dispatch
variable {V E D T : Type} [Fintype V] [DecidableEq V] [QCode V]
    [Fintype E] [DecidableEq E] [DecidableEq T] [QCode T]
    {g : Net V E D} {f : T → Menu D}
    {X S L : Finset T} {Y U : T → ℚ} {q : V → V → ℚ}
    {C : Dial} {d : Chart} {m : Scale}

noncomputable section
open scoped Classical

abbrev Boxes (T : Type) := List (Finset T × Finset T)

variable {bs : Boxes T} {z : Finset T × Finset T}


def layer (C : Dial) (Y : T → ℚ) (S : Finset T) :=
  (below C Y S,S \ below C Y S)

def lineup (C : Dial) (Y : T → ℚ) (n : ℕ) (S : Finset T) : Boxes T :=
  ((trail (below C Y) n S).filter (fun s => decide (s≠∅))).map (layer C Y)

def Inside (X : Finset T) (bs : Boxes T) : Prop :=
  ∀ z ∈ bs,z.1 ⊆ X ∧ z.2 ⊆ X

omit [DecidableEq T] [QCode T] in
theorem Inside.rest {bs' : Boxes T} (h : Inside X bs) (he : bs' ⊆ bs) :
    Inside X bs' := fun _ ha => h _ (he ha)

omit [DecidableEq T] [QCode T] in
theorem Inside.shift (h : Inside X (z::bs)) : Inside X bs :=
  h.rest (List.tail_subset (z::bs))

omit [QCode T] in
theorem aligned (C : Dial) (Y : T → ℚ) (n : ℕ) (S : Finset T) :
    (lineup C Y n S).length ≤ n ∧ Inside S (lineup C Y n S) := by
  constructor
  · rw [lineup,List.length_map]
    exact (List.length_filter_le ..).trans (trail_length ..).le
  intro z hz
  obtain ⟨A,ha,rfl⟩ := List.mem_map.mp hz
  have hh : A ⊆ S := (trail_closed (p:=fun t => t ⊆ S) (f:=below C Y) Subset.rfl
    (fun _ h => (lower_subset ..).trans h) n).2 _ (List.mem_filter.mp ha).1
  exact ⟨(lower_subset ..).trans hh,Subset.trans sdiff_subset hh⟩

omit [QCode T] in
theorem at_empty (C : Dial) (Y : T → ℚ) (n : ℕ) :
    lineup C Y n ∅=[] := by
  have hz : below C Y ∅=∅ := subset_empty.mp (lower_subset ..)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lineup,trail,List.filter_cons,hz]
    simpa only [lineup,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false] using ih

def layers (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial) (bs : Boxes T) :=
  bs.foldr (fun z => Dispatch.add Y U C z.1 z.2) (start g f)

theorem compute_eq (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ)
    (C : Dial) (n : ℕ) (S : Finset T) :
    compute g f Y U C n S=layers g f Y U C (lineup C Y n S) := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    rw [compute]
    split
    next h => rw [h,at_empty]; rfl
    next h =>
      have hs : lineup C Y (n+1) S = layer C Y S :: lineup C Y n (below C Y S) := by
        rw [lineup,trail,List.filter_cons,ite_eq_left (decide_eq_true h),List.map_cons];rfl
      dsimp only
      rw [hs,ih];rfl

def rollPrice (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial)
    (z : Finset T × Finset T) (q : V → V → ℚ) :=
  nextQuote g f z.1 z.2 q Y U C
def quotes (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial) (bs : Boxes T) :=
  bs.foldr (rollPrice g f Y U C) (Sale.direct g)

theorem fees_layers (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial)
    (bs : Boxes T) :
    (layers g f Y U C bs).cost = quotes g f Y U C bs := by
  induction bs with
  | nil => rfl
  | cons z l ih =>
    change (Dispatch.add _ _ _ _ _ (layers g f Y U C l)).cost=
      nextQuote g f z.1 z.2 (quotes g f Y U C l) Y U C
    simp only [Dispatch.add]
    rw [R67.Net.Band.Desk.fetch_buffer (by simp),ih]

theorem Inputs.running (h : Inputs d m g C f Y U X)
    (he : Inside X bs) (x y : V) :
    (d.grow (bs.length*sweepCost C X.card)).accepts m (quotes g f Y U C bs x y) := by
  induction bs generalizing x y with
  | nil => exact (h.direct _ _).raise _
  | cons z bs ih =>
    have hh := he z List.mem_cons_self
    have ht := (h.lift (bs.length*sweepCost C X.card)).step
      hh.1 hh.2 (ih he.shift) x y
    exact ht.exportTo (by rw [List.length_cons,Nat.succ_mul])

end
end R65.Supply.Road

/- TimeFlags -/
namespace R65.Supply.Road
open Finset
open Tempo (Scale Chart trail trail_length trail_closed views containsView newView through)
open R67 hiding Net Width Pouch center packSize prec Menu Setup Stamp
open R67.Net (peak)
open R67.Parcel (Spec Device device Supplied)
open R67.Parcel.Dispatch (result)
open R65.Supply.Net (allowanceRate)
open R65.Supply.Sale R65.Supply.Sale.Bucket R65.Supply.Sale.Dispatch
variable {V E D T : Type} [Fintype V] [DecidableEq V] [QCode V]
    [Fintype E] [DecidableEq E] [DecidableEq T] [QCode T]
    {g : Net V E D} {f : T → Menu D}
    {X S L : Finset T} {Y U : T → ℚ} {q : V → V → ℚ}
    {C : Dial} {d : Chart} {m : Scale}

noncomputable section
open scoped Classical


variable {bs : Boxes T} {z : Finset T × Finset T}

abbrev Stamp (T : Type) := (Finset T × Finset T) × Boxes T
abbrev Marker (V T : Type) := Stamp T × Spec V T
def checkStamp (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial)
    (t : Stamp T) : List (Marker V T) :=
  let q := quotes g f Y U C t.2
  ((failing U (primitive g f Y C t.1.1 t.1.2 q)).map (fun j => (t,j))).toList

def marker (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial)
    (bs : Boxes T) : Option (Marker V T) :=
  ((views bs).reverse.flatMap (checkStamp g f Y U C)).head?

def ticket (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial)
    (t : Marker V T) :=
  let w := layers g f Y U C t.1.2
  alert w.cost Y C t.1.1.1 t.1.1.2 w.dispatch t.2

theorem marker_step (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial)
    (z : Finset T × Finset T) (bs : Boxes T) :
    marker g f Y U C (z::bs) =
      match marker g f Y U C bs with
      | some j => some j
      | none => (failing U (primitive g f Y C z.1 z.2 (quotes g f Y U C bs))).map
          (fun j => ((z,bs),j)) := by
  unfold marker
  rw [through,List.reverse_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil]
  cases (views bs).reverse.flatMap (checkStamp g f Y U C) with
  | cons => rfl
  | nil =>
    dsimp only [checkStamp]
    cases failing U (primitive g f Y C z.1 z.2 (quotes g f Y U C bs)) <;> rfl

theorem marker_maps (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial)
    (bs : Boxes T) :
    (layers g f Y U C bs).first = (marker g f Y U C bs).map (ticket g f Y U C) := by
  induction bs with
  | nil => rfl
  | cons z bs ih =>
    change spot Y U C z.1 z.2 (layers g f Y U C bs)=_
    rw [spot,ih,marker_step]
    cases marker g f Y U C bs with
    | some => rfl
    | none =>
      rw [fees_layers]
      simp only [Option.map_none,Option.map_map,Function.comp_def,ticket,fees_layers]

theorem marker_kept {w : Marker V T} (e : marker g f Y U C bs=some w) (h : Inside X bs) :
    w.1.1.1 ⊆ X ∧ w.1.1.2 ⊆ X ∧ Inside X w.1.2 ∧ w.1.2.length ≤ bs.length ∧
      w.2.2.2.1 ⊆ X := by
  obtain ⟨⟨z,t⟩,hz,hj⟩ := List.mem_flatMap.mp (List.mem_of_mem_head? e)
  have hs : z::t <:+ bs := containsView (List.mem_reverse.mp hz)
  have hl := h.rest hs.subset
  have hh := hl _ List.mem_cons_self
  obtain ⟨j,he,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hj)
  have hm := (mem_filter.mp (mem_serial.mp (List.mem_of_mem_head? he))).1
  exact ⟨hh.1,hh.2,hl.shift,(Nat.le_succ _).trans hs.length_le,
    (in_pieces.mp hm).1.trans hh.2⟩
end
end R65.Supply.Road
