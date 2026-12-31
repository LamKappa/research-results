import RP.SF165.Supply.Sketch
import RP.SF165.Supply.Routes

/-! The actual dispatch runs in a single prefix. Negative pieces redeem
only the optional IDs they realized. No principal payment is made on a
partial return. -/

/- ShipCounter -/
namespace R65.Supply.Sale.Dispatch
noncomputable section
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Stops Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open R65.Supply.Net
open R67.Parcel (light_class Spec Device device Posted listPrice Supplied)
open R67.Parcel.Dispatch (result table_equals)
open Finset
open scoped Classical
variable {V E D I : Type} [QCode V] [QCode I] [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m : Bucket.Dial} {n r α β κ f : ℕ}
variable [Fintype E] {rt : Router g a} {act : Action g a} {e d : Receipt g a H}

open Bucket
variable {y₀ : I → ℚ} {j₀ : I → ℕ} {ls : List (Finset (Spec V I))}


/-- The per-rank allowance grows additively. Across disjoint layers
the coefficient is bounded by three times the leg budget per name. -/
def overhead (m : Dial) (L : Finset I) := lengthBound m * (3*L.card)

omit [DecidableEq I] in
omit [QCode I] in
theorem overhead_mono (m : Dial) (h : L ⊆ S) : overhead m L ≤ overhead m S :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_card h))

omit [QCode I] in
theorem overhead_add (hs : Disjoint L S) (hn : S.Nonempty) (m : Dial) :
    overhead m L + lengthBound m * (2*S.card+1) ≤ overhead m (L ∪ S) := by
  unfold overhead
  rw [← Nat.left_distrib,card_union_of_disjoint hs]
  have hh := card_pos.mpr hn
  exact Nat.mul_le_mul_left _ (by omega)

omit [QCode V] [QCode I] in
theorem Delivers.allow (hd : Delivers g a L u h q κ rt)
    (hs : L ⊆ S) (hc : κ ≤ β) : Delivers g a S u h q β rt := by
  have ha : Desk g a u S h q := by
    exact ⟨hd.desk.fee,hd.desk.nonneg⟩
  refine ⟨ha,?_⟩
  intro x y hxy H P hx
  obtain ⟨h1,h2,h3⟩ := hd.use _ _ hxy H P hx
  exact ⟨h1.allow hs,h2,(h3.up h1 hc).allow hs le_rfl⟩

def radius (m : Dial) (y₀ : I → ℚ) (S : Finset I) := m.lamp.radius*peak y₀ S

def routeUp (L S : Finset I) (q : V → V → ℚ) (y₀ u : I → ℚ) (m : Dial)
    (rt : Router g a) : Router g a :=
  higher S q u (allowanceRate y₀) (top m y₀ L) (radius m y₀ S) (space m) (lengthBound m)
    (window m) (2*S.card+1) rt

def nextQuote (g : Net V E D) (a : I → Menu D) (L S : Finset I)
    (q : V → V → ℚ) (y₀ u : I → ℚ) (m : Dial) :=
  let d := device (primitive g a y₀ m L S q) u (allowanceRate y₀)
  let paths := result d (window m) (2*S.card+1)
  R67.Net.Band.Desk.square univ.serial 0 fun x y => d.fee (paths x y)

theorem nextQuote_eq (g : Net V E D) (a : I → Menu D) (q : V → V → ℚ) (u : I → ℚ)
    (h : Stride m y₀ L S) (hn : S.Nonempty) :
    nextQuote g a L S q y₀ u m = (layer h hn).cost g a q u := by
  unfold nextQuote
  rw [R67.Net.Band.Desk.square_eq (by simp)]
  funext x y
  exact table_equals _ _ _ _ _

theorem up_ok (hd : Delivers g a L u (top m y₀ L) q (overhead m L) rt)
    (hs : Stride m y₀ L S) (hn : S.Nonempty)
    (ht : ∀ j ∈ primitive g a y₀ m L S q, ¬negative u j) :
    Delivers g a (L ∪ S) u (top m y₀ (L ∪ S)) (nextQuote g a L S q y₀ u m)
      (overhead m (L ∪ S)) (routeUp L S q y₀ u m rt) := by
  let z := layer hs hn
  have hb := higher_ok hd hs.dist.1 z.nonnegative z.gap z.base z.full z.distance z.positive
    (Nat.succ_pos (2*S.card)) ht
  have he : top m y₀ (L ∪ S) = 4*z.radius := by
    rw [hs.top_eq hn]; rfl
  rw [he,nextQuote_eq g a q u hs hn]
  exact hb.allow (Subset.refl _) (overhead_add hs.dist.1 hn m)
end
end R65.Supply.Sale.Dispatch

/- ShipAlert -/
namespace R65.Supply.Sale.Dispatch
noncomputable section
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Stops Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open R65.Supply.Net
open R67.Parcel (light_class Spec Device device Posted listPrice Supplied)
open R67.Parcel.Dispatch (result table_equals)
open Finset
open scoped Classical
variable {V E D I : Type} [QCode V] [QCode I] [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m : Bucket.Dial} {n r α β κ f : ℕ}
variable [Fintype E] {rt : Router g a} {act : Action g a} {e d : Receipt g a H}

open Bucket
variable {y₀ : I → ℚ} {j₀ : I → ℕ} {ls : List (Finset (Spec V I))}


def Expedited (g : Net V E D) (a : I → Menu D) (u : I → ℚ) (S : Finset I)
    (ls : List (Finset (Spec V I))) (F : Finset E) (A : Finset I) :=
  A ⊆ S ∧ (∀ i ∈ A, Known g a F i) ∧
  ∃ board ∈ ls, ∃ x y B c, (x,y,B,c) ∈ board ∧
    c < (∑ i ∈ B, u i) ∧ B ⊆ A ∧ g.walk F x y ∧
    Cfg.phys*g.bill F-(∑ i ∈ A, earned g a u F i) ≤ c-(∑ i ∈ B, u i)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq I] in
omit [QCode V] [QCode I] in
theorem Expedited.profit (h : Expedited g a u S ls F A) :
    Cfg.phys*g.bill F < ∑ i ∈ A, earned g a u F i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h1,_,_,h2⟩ := h
  exact sub_neg.mp (h2.trans_lt (sub_neg.mpr h1))

structure Cargo (E I : Type) where
  items : Finset E
  names : Finset I
  ticks : ℕ

def loadOut (e : Receipt g a H) : Cargo E I := ⟨e.out.material,e.out.claims,e.ticks⟩
def firstBudget (m : Dial) (L : Finset I) :=
  lengthBound m + overhead m L * (1+L.card)

omit [DecidableEq I] in
omit [QCode I] in
theorem first_mono (m : Dial) (hs : L ⊆ S) : firstBudget m L ≤ firstBudget m S :=
  Nat.add_le_add_left (Nat.mul_le_mul (overhead_mono _ hs)
    (Nat.add_le_add_left (card_le_card hs) _)) _

def alert (q : V → V → ℚ) (y₀ : I → ℚ) (m : Dial) (L S : Finset I)
    (rt : Router g a) (z : Spec V I) : Cargo E I :=
  let x := z.1
  let fill := fulfill q (top m y₀ L) (radius m y₀ S) (lengthBound m) rt
    x z.2.1 z.2.2.1 z.2.2.2
  loadOut (fill {x} (beginAt g a {x}))

def AlertOK (g : Net V E D) (a : I → Menu D) (u : I → ℚ) (S : Finset I) (m : Dial)
    (ls : List (Finset (Spec V I))) (d : Cargo E I) :=
  ¬Clear u ls ∧ Expedited g a u S ls d.items d.names ∧ d.ticks ≤ firstBudget m S

omit [QCode I] in
theorem alert_ok {j : Spec V I} (hd : Delivers g a L u (top m y₀ L) q (overhead m L) rt)
    (hs : Disjoint L S)
    (hj : j ∈ primitive g a y₀ m L S q) (hn : negative u j) (ls : List (Finset (Spec V I))) :
    AlertOK g a u (L ∪ S) m (primitive g a y₀ m L S q :: ls) (alert q y₀ m L S rt j) := by
  obtain ⟨x,y,B,c⟩ := j
  have hB : B ⊆ S := (in_pieces.mp hj).1
  let P := beginAt g a {x}
  let e := fulfill q (top m y₀ L) (radius m y₀ S) (lengthBound m) rt
    x y B c {x} P
  obtain ⟨hq,hb,hp,ht⟩ := fulfill_ok hd hj (hs.mono_right hB)
    (P:=P) (starts _ _ (mem_singleton_self _)) (disjoint_empty_right B)
  have hj' : e.out.claims ⊆ L ∪ B := by simpa [P,beginAt,e,radius] using hq.only
  have h4 : joinsPaid P e.out=0 := by rw [joinsPaid,one_start,one_start]; simp
  have h5 : debit u P=0 := by simp [P,beginAt,debit]
  change charge u P e.out ≤ _ + _ * joinsPaid P e.out at hp
  rw [charge,h4,h5,sub_zero,mul_zero,add_zero] at hp
  refine ⟨fun h => h _ (List.mem_cons_self ..) _ hj hn,
    ⟨hj'.trans (union_subset_union (Subset.refl _) hB),e.out.known,_,List.mem_cons_self ..,
      x,y,B,c,hj,hn,hb,hq.path,(e.out.collected u).trans hp⟩,?_⟩
  have hh := ht (L ∪ S) (union_subset_union (Subset.refl _) hB)
  have he : potential P (L ∪ S) = 1+(L ∪ S).card := by
    rw [potential,one_start];simp [P,beginAt]
  rw [he] at hh
  exact (Nat.le_add_right _ _).trans (hh.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (overhead_mono m subset_union_left)) _))

omit [Fintype V] [DecidableEq V] [DecidableEq I] [Fintype E] in
omit [QCode V] in
omit [QCode I] in
theorem AlertOK.inherit {d : Cargo E I} (h : AlertOK g a u L m ls d)
    (U : Finset (Spec V I)) (hs : L ⊆ S) : AlertOK g a u S m (U::ls) d := by
  obtain ⟨hn,⟨h1,h2,V,hv,h3⟩,ht⟩ := h
  exact ⟨fun hc => hn (fun _ he => hc _ (List.mem_cons_of_mem _ he)),
    ⟨h1.trans hs,h2,V,List.mem_cons_of_mem _ hv,h3⟩,ht.trans (first_mono _ hs)⟩
end
end R65.Supply.Sale.Dispatch

/- ShipPrint -/
namespace R65.Supply.Sale.Dispatch
noncomputable section
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Stops Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open R65.Supply.Net
open R67.Parcel (light_class Spec Device device Posted listPrice Supplied)
open R67.Parcel.Dispatch (result table_equals)
open Finset
open scoped Classical
variable {V E D I : Type} [QCode V] [QCode I] [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m : Bucket.Dial} {n r α β κ f : ℕ}
variable [Fintype E] {rt : Router g a} {act : Action g a} {e d : Receipt g a H}

open Bucket
variable {y₀ : I → ℚ} {j₀ : I → ℕ} {ls : List (Finset (Spec V I))}


structure Deck (g : Net V E D) (a : I → Menu D) where
  cost : V → V → ℚ
  dispatch : Router g a
  boards : List (Finset (Spec V I))
  first : Option (Cargo E I)

variable {w₀ : Deck g a}

structure Exact (g : Net V E D) (a : I → Menu D) (y₀ u : I → ℚ) (m : Dial)
    (L : Finset I) (w : Deck g a) : Prop where
  clean : w.first=none → Nonempty (Sketch g a y₀ u m L w.cost) ∧
    Delivers g a L u (top m y₀ L) w.cost (overhead m L) w.dispatch
  trigger : ∀ d, w.first=some d → AlertOK g a u L m w.boards d

def start (g : Net V E D) (a : I → Menu D) : Deck g a :=
  ⟨direct g,immediate g a,[],none⟩

omit [QCode V] [QCode I] in
theorem start_ok (g : Net V E D) (a : I → Menu D) (y₀ u : I → ℚ) (m : Dial) :
    Exact g a y₀ u m ∅ (start g a) := by
  refine ⟨fun _ => ⟨⟨origin g a y₀ u m⟩,?_⟩,by simp [start]⟩
  rw [show top m y₀ ∅=0 by simp [top,peak],show overhead m (∅ : Finset I)=0 by simp [overhead]]
  exact start_here g a u

instance negativeDec (u : I → ℚ) (j : Spec V I) : Decidable (negative u j) := by
  unfold negative;infer_instance

def failing (u : I → ℚ) (U : Finset (Spec V I)) :=
  (U.filter (negative u)).serial.head?

def spot (y₀ u : I → ℚ) (m : Dial) (L S : Finset I) (w : Deck g a) :=
  let B := primitive g a y₀ m L S w.cost
  match w.first with
  | some x => some x
  | none => (failing u B).map (alert w.cost y₀ m L S w.dispatch)

def add (y₀ u : I → ℚ) (m : Dial) (L S : Finset I) (w : Deck g a) : Deck g a :=
  let values := R67.Net.Band.Desk.buffer univ.serial (nextQuote g a L S w.cost y₀ u m)
  { cost := R67.Net.Band.Desk.fetch 0 values
    dispatch := routeUp L S w.cost y₀ u m w.dispatch
    boards := primitive g a y₀ m L S w.cost :: w.boards
    first := spot y₀ u m L S w }

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem no_failure {U : Finset (Spec V I)} (h : failing u U = none) :
    ∀ j ∈ U, ¬negative u j := by
  intro j hj h'
  have he := mem_serial.mpr (show j ∈ U.filter (negative u) from mem_filter.mpr ⟨hj,h'⟩)
  rw [List.head?_eq_none_iff.mp h] at he
  contradiction

theorem Exact.append (h0 : Exact g a y₀ u m L w₀)
    (hs : Stride m y₀ L S) (hn : S.Nonempty) :
    Exact g a y₀ u m (L ∪ S) (add y₀ u m L S w₀) := by
  let U := primitive g a y₀ m L S w₀.cost
  have h1 := nextQuote_eq g a w₀.cost u hs hn
  constructor
  · intro he
    change spot y₀ u m L S w₀=none at he
    rw [spot] at he
    cases hx : w₀.first with
    | some d => rw [hx] at he;contradiction
    | none =>
      rw [hx] at he
      have h2 := no_failure (U:=U) (u:=u) (Option.map_eq_none_iff.mp he)
      obtain ⟨hc,hd⟩ := h0.clean hx
      refine ⟨?_,?_⟩
      case refine_2 =>
        dsimp only [add]
        rw [R67.Net.Band.Desk.fetch_buffer (by simp)]
        exact up_ok hd hs hn h2
      dsimp only [add]
      rw [R67.Net.Band.Desk.fetch_buffer (by simp),h1]
      exact hc.some.extend hs hn h2
  · intro d he
    change spot y₀ u m L S w₀=some d at he
    rw [spot] at he
    cases hx : w₀.first with
    | some r =>
      rw [hx] at he
      obtain rfl := Option.some.inj he
      exact (h0.trigger _ hx).inherit U subset_union_left
    | none =>
      rw [hx] at he
      obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp he
      have hj' : j ∈ U.filter (negative u) := by
        apply mem_serial.mp
        exact List.mem_of_mem_head? (show j ∈ failing u U by rw [show failing u U=_ from hj];simp)
      obtain ⟨hu,hneg⟩ := mem_filter.mp hj'
      exact alert_ok (h0.clean hx).2 hs.dist.1 hu hneg w₀.boards
end
end R65.Supply.Sale.Dispatch

/- PortShelves -/
namespace R65.Supply.Sale.Dispatch
noncomputable section
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Stops Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open R65.Supply.Net
open R67.Parcel (light_class Spec Device device Posted listPrice Supplied)
open R67.Parcel.Dispatch (result table_equals)
open Finset
open scoped Classical
variable {V E D I : Type} [QCode V] [QCode I] [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m : Bucket.Dial} {n r α β κ f : ℕ}
variable [Fintype E] {rt : Router g a} {act : Action g a} {e d : Receipt g a H}

open Bucket
variable {y₀ : I → ℚ} {j₀ : I → ℕ} {ls : List (Finset (Spec V I))}


def compute (g : Net V E D) (a : I → Menu D) (y₀ u : I → ℚ) (m : Dial) :
    ℕ → Finset I → Deck g a
  | 0,_ => start g a
  | n+1,S =>
    if S=∅ then start g a else
      let L := below m y₀ S
      add y₀ u m L (S \ L) (compute g a y₀ u m n L)

theorem compute_ok (g : Net V E D) (a : I → Menu D) (u : I → ℚ)
    (hs : Scale m y₀ S j₀) (hα : α < shifts)
    (hh : ∀ i ∈ S, j₀ i % shifts ≠ α) (hn : S.card ≤ n) :
    Exact g a y₀ u m S (compute g a y₀ u m n S) := by
  induction n generalizing S with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    rw [he];exact start_ok _ _ _ _ _
  | succ n ih =>
    rw [compute]
    split
    next h => rw [h];exact start_ok _ _ _ _ _
    next h =>
      have h1 := strict m hs.pos (nonempty_iff_ne_empty.mpr h)
      have h2 := ih (hs.sub h1.1) (fun v hv => hh v (h1.1 hv))
        (Nat.le_of_lt_succ ((card_lt_card h1).trans_le hn))
      have h3 := hs.sub (show S \ below m y₀ S ⊆ S from sdiff_subset)
      have h4 : Stride m y₀ (below m y₀ S) (S \ below m y₀ S) :=
        ⟨well_separated y₀ S,h3.pos,fun _ hy => cluster_bound h3 (indivisible hs.pos)
          hα (fun v hv => hh v (mem_sdiff.mp hv).1) hy⟩
      have h5 := h2.append h4 (sdiff_nonempty.mpr h1.2)
      rwa [union_sdiff_of_subset h1.1] at h5

def decks (g : Net V E D) (a : I → Menu D) (y₀ u : I → ℚ) (m : Dial) (S : Finset I) :=
  let j := labels m y₀ S.card S
  R67.Net.Band.Desk.memo (univ : Finset (key S)).serial (start g a) fun e =>
    let U := names y₀ S j e
    compute g a y₀ u m U.card U

theorem decks_ok (g : Net V E D) (a : I → Menu D) (u : I → ℚ)
    (m : Dial) (hy : ∀ i ∈ S, 0 < y₀ i) (e : key S) :
    Exact g a y₀ u m (names y₀ S (labels m y₀ S.card S) e) (decks g a y₀ u m S e) := by
  have hj := (labels_ok m hy le_rfl).1
  have hs : names y₀ S (labels m y₀ S.card S) e ⊆ S := filter_subset _ _
  unfold decks
  rw [R67.Net.Band.Desk.memo_at _ _ (mem_serial.mpr (mem_univ _))]
  exact compute_ok g a u (hj.sub hs) e.2.isLt (fun _ h => (mem_filter.mp h).2.2) le_rfl

end
end R65.Supply.Sale.Dispatch
