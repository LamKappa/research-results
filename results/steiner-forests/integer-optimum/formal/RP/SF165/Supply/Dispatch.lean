import RP.SF165.Supply.Ship

/-! A price winner and the rejection guarantee for each lower price query. -/

/- ShipChoice -/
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

variable (hy : ∀ i ∈ S, 0 < y₀ i)
variable {pv : V × V}

def each (g : Net V E D) (a : I → Menu D) (y₀ u : I → ℚ) (m : Dial) (S : Finset I) :
    Option (key S) → Posted V
  | none => (0,direct g)
  | some e => (top m y₀ (names y₀ S (labels m y₀ S.card S) e),
      (decks g a y₀ u m S e).cost)

def how (g : Net V E D) (a : I → Menu D) (y₀ u : I → ℚ) (m : Dial) (S : Finset I) :
    Option (key S) → Router g a
  | none => immediate g a
  | some e => (decks g a y₀ u m S e).dispatch

def preferred (g : Net V E D) (a : I → Menu D) (y₀ u : I → ℚ) (m : Dial)
    (S : Finset I) (v : V × V) :=
  ForestDP.argmin (fun k => listPrice v (each g a y₀ u m S k)) univ.serial none

def bookRow (g : Net V E D) (a : I → Menu D) (y₀ u : I → ℚ) (m : Dial)
    (S : Finset I) (v : V × V) := each g a y₀ u m S (preferred g a y₀ u m S v)

def sendBy (g : Net V E D) (a : I → Menu D) (y₀ u : I → ℚ) (m : Dial)
    (S : Finset I) (v : V × V) := how g a y₀ u m S (preferred g a y₀ u m S v) v.1 v.2

def amount (g : Net V E D) (a : I → Menu D) (y₀ u : I → ℚ) (m : Dial)
    (S : Finset I) (v : V × V) :=
  if R67.Net.Band.Desk.can g univ v.1 v.2 then listPrice v (bookRow g a y₀ u m S v) else 0

def weight (g : Net V E D) (a : I → Menu D) (y₀ u : I → ℚ) (m : Dial)
    (S : Finset I) (v : V × V) := (bookRow g a y₀ u m S v).1

def Clean (g : Net V E D) (a : I → Menu D) (y₀ u : I → ℚ) (m : Dial) (S : Finset I) :=
  ∀ e, (decks g a y₀ u m S e).first=none

include hy in
theorem each_ok (hc : Clean g a y₀ u m S) (k : Option (key S)) :
    let t := each g a y₀ u m S k
    Delivers g a S u t.1 t.2 (overhead m S) (how g a y₀ u m S k) := by
  cases k with
  | none => exact (start_here g a u).allow (empty_subset _) (Nat.zero_le _)
  | some e =>
    have hs : names y₀ S (labels m y₀ S.card S) e ⊆ S := filter_subset _ _
    exact ((decks_ok g a u m hy e).clean (hc _)).2.allow hs (overhead_mono _ hs)
end
end R65.Supply.Sale.Dispatch

/- ShipDriver -/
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

variable {Z₀ : Finset (V × V)} {pv : V × V} {pr tax₁ : V × V → ℚ}
    {fn : V × V → Action g a}


structure Driver (g : Net V E D) (a : I → Menu D) (L : Finset I) (u : I → ℚ)
    (κ : ℕ) (pr tax₁ : V × V → ℚ) (fn : V × V → Action g a) : Prop where
  nonneg : ∀ v, 0 ≤ tax₁ v
  ship : ∀ v, g.walk univ v.1 v.2 →
    Offers g a L u v.1 v.2 (pr v-2*tax₁ v) (tax₁ v) κ 1 (fn v)

theorem driver (hy : ∀ i ∈ S, 0 < y₀ i) (hc : Clean g a y₀ u m S) :
    Driver g a S u (overhead m S) (amount g a y₀ u m S)
      (weight g a y₀ u m S) (sendBy g a y₀ u m S) := by
  refine ⟨fun v => (each_ok hy hc (preferred g a y₀ u m S v)).desk.fee,?_⟩
  intro v hw
  rw [amount,ite_eq_left ((R67.Net.Band.Desk.can_test _ _ _ _).mpr hw),listPrice,weight,
    add_sub_cancel_right]
  exact (each_ok hy hc (preferred g a y₀ u m S v)).use _ _ hw

omit [Fintype E] in
omit [QCode V] [QCode I] in
theorem introduced (P : Prefix g a H) (L : Finset I) (x : V) :
    potential (P.introduce x) L ≤ potential P L + 1 := by
  have h : groups (P.introduce x) ≤ groups P + 1 := by
    exact_mod_cast P.one_more x
  change groups (P.introduce x) + (L \ P.claims).card ≤ groups P + (L \ P.claims).card + 1
  omega

def depart (fn : V × V → Action g a) (v : V × V) (P : Prefix g a H) :=
  fn v (insert v.1 H) (P.introduce v.1)

omit [QCode V] [QCode I] in
theorem depart_ok (h : Driver g a L u κ pr tax₁ fn)
    (P : Prefix g a H) (hw : g.walk univ pv.1 pv.2) :
    let e := depart fn pv P
    Advance (P.introduce pv.1) e.out L pv.1 pv.2 ∧
    debit u e.out + tax₁ pv*(groups e.out:ℚ) ≤ debit u P + pr pv + tax₁ pv*(groups P:ℚ) ∧
    e.ticks + κ*potential e.out L ≤ 1+κ + κ*potential P L := by
  obtain ⟨ha,hb,hc⟩ := h.ship pv hw _ (P.introduce pv.1)
    ⟨_,mem_insert_self _ _,g.walk_self _ _⟩
  refine ⟨ha,?_,?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (P.one_more pv.1) (h.nonneg pv)
    unfold charge joinsPaid at hb
    have h2 : debit u (P.introduce pv.1) = debit u P := rfl
    unfold depart
    linarith only [hb,h1,h2]
  · have h1 := Nat.mul_le_mul_left κ (introduced P L pv.1)
    rw [Nat.mul_succ] at h1
    have h2 := hc L (Subset.refl _)
    unfold depart
    omega
end
end R65.Supply.Sale.Dispatch

/- ShipOrder -/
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

variable {Z₀ : Finset (V × V)} {pv : V × V} {pr tax₁ : V × V → ℚ}
    {fn : V × V → Action g a}


def highest (tax₁ : V × V → ℚ) (Z : Finset (V × V)) (hn : Z.Nonempty) :=
  ForestDP.argmin (fun v => -tax₁ v) Z.serial (Z.serial.head (by simp [hn.ne_empty]))

omit [Fintype V] [DecidableEq V] in
theorem highest_ok (tax₁ : V × V → ℚ) (Z : Finset (V × V)) (hn : Z.Nonempty) :
    highest tax₁ Z hn ∈ Z ∧ ∀ v ∈ Z, tax₁ v ≤ tax₁ (highest tax₁ Z hn) := by
  have ht := ForestDP.minimum (fun v => -tax₁ v) Z.serial
    (Z.serial.head (by simp [hn.ne_empty]))
  refine ⟨?_,fun _ hv => neg_le_neg_iff.mp (ht.2.2 _ (mem_serial.mpr hv))⟩
  apply mem_serial.mp
  rw [highest]
  rcases ht.1 with h|h
  · rw [h];exact List.head_mem _
  exact h

abbrev Signed (g : Net V E D) (a : I → Menu D) := Σ H : Finset V, Receipt g a H

def visit (tax₁ : V × V → ℚ) (fn : V × V → Action g a) :
    ℕ → Finset (V × V) → ∀ H : Finset V, Prefix g a H → Signed g a
  | 0,_,H,P => ⟨H,P,0⟩
  | n+1,Z,H,P =>
    if hn : Z.Nonempty then
      let v := highest tax₁ Z hn
      let e := depart fn v P
      let R := visit tax₁ fn n (Z.erase v) (insert v.1 H) e.out
      ⟨R.1,R.2.out,e.ticks+R.2.ticks⟩
    else ⟨H,P,0⟩

structure Completes (P : Prefix g a H) (L : Finset I) (u : I → ℚ)
    (pr : V × V → ℚ) (Z : Finset (V × V)) (h : ℚ) (κ : ℕ)
    (r : Signed g a) : Prop where
  sub : P.material ⊆ r.2.out.material
  wins : r.2.out.claims ⊆ L
  provided : Supplied g r.2.out.material Z
  price : debit u r.2.out ≤ debit u P + (∑ v ∈ Z, pr v) + h*(groups P:ℚ)
  counter : r.2.ticks + κ*potential r.2.out L ≤ Z.card*(1+κ) + κ*potential P L

omit [Fintype E] in
omit [QCode V] [QCode I] in
theorem finish (hh : 0 ≤ h) (hc : P.claims ⊆ L) (pr : V × V → ℚ) (u : I → ℚ) (κ : ℕ) :
    Completes P L u pr ∅ h κ ⟨H,P,0⟩ := by
  refine ⟨Subset.refl _,hc,by simp [Supplied],?_,by simp⟩
  simp only [sum_empty,add_zero]
  exact le_add_of_nonneg_right (mul_nonneg hh (Nat.cast_nonneg _))

omit [QCode I] in
theorem visit_ok (d : Driver g a L u κ pr tax₁ fn)
    (hj : Supplied g univ Z₀) (hh : 0 ≤ h) (hb : ∀ v ∈ Z₀, tax₁ v ≤ h)
    (hp : P.claims ⊆ L) (hn : Z₀.card ≤ n) :
    Completes P L u pr Z₀ h κ (visit tax₁ fn n Z₀ H P) := by
  induction n generalizing H P Z₀ h with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    rw [he];exact finish hh hp _ _ _
  | succ n ih =>
    rw [visit]
    split
    next he =>
      let v := highest tax₁ Z₀ he
      let e := depart fn v P
      let R := visit tax₁ fn n (Z₀.erase v) (insert v.1 H) e.out
      obtain ⟨hv,hm⟩ := highest_ok tax₁ Z₀ he
      change v ∈ Z₀ at hv
      obtain ⟨ha,hprice,htick⟩ := depart_ok d P (hj v hv)
      have hsize := card_erase_add_one hv
      have hr : Completes e.out L u pr (Z₀.erase v) (tax₁ v) κ R :=
        ih (fun _ hw => hj _ (mem_erase.mp hw).2) (d.nonneg _)
          (fun _ hw => hm _ (mem_erase.mp hw).2)
          (ha.only.trans (union_subset hp (Subset.refl _))) (by omega)
      refine ⟨Subset.trans ha.sub hr.sub,hr.wins,?_,?_,?_⟩
      · intro w hw
        by_cases h : w=v
        · subst w;exact g.lift_walk ha.path hr.sub
        exact hr.provided _ (mem_erase.mpr ⟨h,hw⟩)
      · change debit u R.2.out ≤ _
        rw [← add_sum_erase Z₀ _ hv]
        change debit u e.out + tax₁ v*(groups e.out:ℚ) ≤ _ at hprice
        linarith only [hprice,hr.price,mul_le_mul_of_nonneg_right (hb v hv)
          (Nat.cast_nonneg (α:=ℚ) (groups P))]
      · change e.ticks + R.2.ticks + κ*potential R.2.out L ≤ _
        rw [← hsize,Nat.succ_mul]
        change e.ticks+κ*potential e.out L ≤ _ at htick
        have h1 := hr.counter
        omega
    next he =>
      rw [not_nonempty_iff_eq_empty.mp he]
      exact finish hh hp _ _ _
end
end R65.Supply.Sale.Dispatch

/- ShipOutput -/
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

variable {Z₀ : Finset (V × V)} {pv : V × V} {pr tax₁ : V × V → ℚ}
    {fn : V × V → Action g a}


def carry (tax₁ : V × V → ℚ) (fn : V × V → Action g a) (Z : Finset (V × V)) :=
  loadOut (visit tax₁ fn Z.card Z ∅ (beginAt g a ∅)).2

def priceBudget (m : Dial) (k s : ℕ) := k * (1+lengthBound m*(3*s)) + lengthBound m*(3*s)*s

def loads (g : Net V E D) (a : I → Menu D) (y₀ u : I → ℚ) (m : Dial) (S : Finset I)
    (Z : Finset (V × V)) :=
  carry (weight g a y₀ u m S) (sendBy g a y₀ u m S) Z

omit [QCode I] in
theorem carry_ok (d : Driver g a L u κ pr tax₁ fn) (hj : Supplied g univ Z₀) :
    let e := carry tax₁ fn Z₀
    e.names ⊆ L ∧ Supplied g e.items Z₀ ∧ (∀ i ∈ e.names, Known g a e.items i) ∧
      Cfg.phys*g.bill e.items - ∑ i ∈ e.names, earned g a u e.items i ≤ ∑ v ∈ Z₀, pr v ∧
      e.ticks ≤ Z₀.card*(1+κ)+κ*L.card := by
  have hh := visit_ok d hj (peak_nn tax₁ Z₀) (fun _ hi => le_peak _ hi)
    (P:=beginAt g a ∅) (empty_subset _) le_rfl
  let r := visit tax₁ fn Z₀.card Z₀ ∅ (beginAt g a ∅)
  refine ⟨hh.wins,hh.provided,r.2.out.known,?_,?_⟩
  · have he : debit u (beginAt g a ∅)=0 := by simp [debit,beginAt]
    have hz : groups (beginAt g a ∅)=0 := by simp [groups,beginAt,spread]
    have ha := hh.price
    rw [he,hz,Nat.cast_zero,mul_zero,zero_add,add_zero] at ha
    exact (r.2.out.collected u).trans ha
  · have h0 : potential (beginAt g a ∅) L=L.card := by simp [potential,beginAt,groups,spread]
    have h1 := hh.counter
    rw [h0] at h1
    exact (Nat.le_add_right _ _).trans h1

theorem dispatch_ok (hy : ∀ i ∈ S, 0 < y₀ i) (hc : Clean g a y₀ u m S)
    (hj : Supplied g univ Z₀) :
    let e := loads g a y₀ u m S Z₀
    e.names ⊆ S ∧ Supplied g e.items Z₀ ∧ (∀ i ∈ e.names, Known g a e.items i) ∧
      Cfg.phys*g.bill e.items - ∑ i ∈ e.names, earned g a u e.items i ≤
        ∑ v ∈ Z₀, amount g a y₀ u m S v ∧
      e.ticks ≤ priceBudget m Z₀.card S.card := by
  exact carry_ok (driver hy hc) hj

def alertIndex (g : Net V E D) (a : I → Menu D) (y₀ u : I → ℚ) (m : Dial) (S : Finset I) :=
  let w := decks g a y₀ u m S
  ((univ : Finset (key S)).filter (fun e => (w e).first.isSome)).serial.head?

theorem unflagged :
    alertIndex g a y₀ u m S=none ↔ Clean g a y₀ u m S := by
  rw [alertIndex,List.head?_eq_none_iff,serial_eq_nil,eq_empty_iff_forall_notMem,Clean]
  simp

theorem flagged (hy : ∀ i ∈ S, 0 < y₀ i) {e : key S}
    (he : alertIndex g a y₀ u m S=some e) :
    ∃ d, (decks g a y₀ u m S e).first=some d ∧
      AlertOK g a u (names y₀ S (labels m y₀ S.card S) e) m (decks g a y₀ u m S e).boards d := by
  unfold alertIndex at he
  have hh := List.mem_of_mem_head? (a:=e) (l:=((univ : Finset (key S)).filter
    (fun i => (decks g a y₀ u m S i).first.isSome)).serial) (by simp [he])
  have h0 := (mem_filter.mp (mem_serial.mp hh)).2
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp h0
  exact ⟨r,hr,(decks_ok g a u m hy e).trigger r hr⟩
end
end R65.Supply.Sale.Dispatch

/- DockQuote -/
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

variable {Z₀ : Finset (V × V)} {pv : V × V} {pr tax₁ : V × V → ℚ}
    {fn : V × V → Action g a}



theorem low (i : Option (key S)) (hw : g.walk univ pv.1 pv.2) :
    amount g a y₀ u m S pv ≤ listPrice pv (each g a y₀ u m S i) := by
  rw [amount,ite_eq_left ((R67.Net.Band.Desk.can_test _ _ _ _).mpr hw)]
  exact (ForestDP.minimum (fun k => listPrice pv (each g a y₀ u m S k)) univ.serial none).2.2 i
    (mem_serial.mpr (mem_univ _))

theorem amount_nn (hy : ∀ i ∈ S,0 < y₀ i) (hc : Clean g a y₀ u m S) :
    ∀ e,0 ≤ amount g a y₀ u m S e := by
  intro e
  rw [amount]
  split
  next h =>
    have ht := (each_ok hy hc (preferred g a y₀ u m S e)).desk
    exact add_nonneg (ht.nonneg _ _ ((R67.Net.Band.Desk.can_test _ _ _ _).mp h))
      (mul_nonneg (by norm_num) ht.fee)
  exact le_rfl

theorem cheapest_table (hy : ∀ i ∈ S,0 < y₀ i) (hc : Clean g a y₀ u m S)
    (hu : ∀ i ∈ S,u i ≤ y₀ i)
    (hm : Near g a S y₀ m.lamp.M) :
    g.Folded a y₀ u S (amount g a y₀ u m S) m.lamp (frac m) := by
  apply from_print (label:=labels m y₀ S.card S) hy hu hm
  · intro v hv
    simpa [listPrice,each] using low (a:=a) (y₀:=y₀) (u:=u) (m:=m) (S:=S) none hv
  intro e
  have h := (decks_ok g a u m hy e).clean (hc _)
  exact ⟨_,h.1,fun _ hv => low (some e) hv⟩

theorem deal (hy : ∀ i ∈ S, 0 < y₀ i)
    {e : key S} (he : alertIndex g a y₀ u m S=some e) :
    ∃ d, (decks g a y₀ u m S e).first=some d ∧
      d.names ⊆ S ∧ (∀ i ∈ d.names,Known g a d.items i) ∧
      Cfg.phys*g.bill d.items < ∑ i ∈ d.names,earned g a u d.items i := by
  obtain ⟨d,h₁,h₂⟩ := flagged hy he
  exact ⟨d,h₁,h₂.2.1.1.trans (filter_subset _ _),h₂.2.1.2.1,h₂.2.1.profit⟩

end
end R65.Supply.Sale.Dispatch
