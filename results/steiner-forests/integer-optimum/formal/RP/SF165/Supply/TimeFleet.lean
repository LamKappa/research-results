import RP.SF165.Supply.TimeMotion
/-! A priced root task is executed exactly once in the chosen common
order. Neither a budget nor another comparison is used as an input. -/

/- TimeOrders -/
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

variable {H : Finset V} {A A' : Sale.Prefix g f H} {s : Stamp T}
    {a b v : V} {n N : ℕ} {l : List (V × V)}

variable {A'' : Sale.Prefix g f H} {i : Job V T} {t r : List (Job V T)} {k h : ℕ}
open Function

variable {p : Frame g f H}


structure Train (g : Net V E D) (f : T → Menu D) where
  left : Finset (V × V)
  roots : Finset V
  stock : Sale.Prefix g f roots

namespace Train

def data [DecidableEq D] (p : Train g f) :=
  (p.left,p.roots,p.stock.material,p.stock.claims,Sale.record p.stock)
def delivered (p : Train g f) := (p.stock.material,p.stock.claims)

instance trainCode [DecidableEq D] [QCode D] [QCode E] (g : Net V E D) (f : T → Menu D) :
    QCode (Train g f) where
  word p := QCode.word p.data
  sep := by
    intro a b h
    have he := QCode.sep h
    obtain ⟨l,r,p⟩ := a
    obtain ⟨m,s,q⟩ := b
    simp only [data,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,h₁,h₂,h₃⟩ := he
    exact congrArg (Train.mk l r) (Sale.record_unique h₁ h₂ h₃)

def turn (Y U : T → ℚ) (C : Dial) (X : Finset T) (p : Train g f) : Train g f :=
  if h : p.left.Nonempty then
    let v := highest (weight g f Y U C X) p.left h
    let e := depart (sendBy g f Y U C X) v p.stock
    ⟨p.left.erase v,insert v.1 p.roots,e.out⟩
  else p

def Sound (X : Finset T) (p : Train g f) :=
  Supplied g univ p.left ∧ p.stock.claims ⊆ X

theorem steady (hy : ∀ i ∈ X,0 < Y i) (hc : Clean g f Y U C X) {p : Train g f} (he : Sound X p) :
    Sound X (turn Y U C X p) := by
  rw [turn]
  split
  next hh =>
    let v := highest (weight g f Y U C X) p.left hh
    have hv : g.walk univ v.1 v.2 := he.1 v (highest_ok _ _ hh).1
    exact ⟨fun z hz => he.1 z (mem_erase.mp hz).2,
      (admits hy hc p.stock he.2 (v:=v) hv).1⟩
  exact he

theorem turns (hy : ∀ i ∈ X,0 < Y i) (hc : Clean g f Y U C X) {p : Train g f} (he : Sound X p)
    (n : ℕ) : Sound X ((turn Y U C X)^[n] p) := by
  induction n with
  | zero => exact he
  | succ n ih => rw [iterate_succ_apply'];exact steady hy hc ih

theorem trace (Y U : T → ℚ) (C : Dial) (X : Finset T) (n : ℕ) (p : Train g f) :
    ((turn Y U C X)^[n] p).delivered =
      delivery (loadOut (visit (weight g f Y U C X) (sendBy g f Y U C X)
        n p.left p.roots p.stock).2) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [visit]
    by_cases hh : p.left.Nonempty
    · rw [dite_eq_left hh,iterate_succ_apply,ih,turn,dite_eq_left hh];rfl
    have he : turn Y U C X p=p := dite_eq_right hh
    rw [dite_eq_right hh,iterate_fixed he];rfl

def zero (g : Net V E D) (f : T → Menu D) (Z : Finset (V × V)) : Train g f :=
  ⟨Z,∅,beginAt g f ∅⟩

theorem loaded (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial)
    (X : Finset T) (Z : Finset (V × V)) :
    ((turn Y U C X)^[Z.card] (zero g f Z)).delivered =
      delivery (Dispatch.loads g f Y U C X Z) :=
  trace Y U C X Z.card (zero g f Z)
end Train
end
end R65.Supply.Road
namespace R65.Supply.Cost
noncomputable section
open Tempo (Scale Word)
open Tempo.Joint
open QCode Finset
open R67 hiding Net Menu Width Pouch center packSize prec Setup Stamp
open R65.Supply.Sale
open scoped Classical

variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i,V i} {e : ∀ i,E i} {d : ∀ i,D i}
    {T : I → Type} [∀ i,QCode (T i)] [∀ i,DecidableEq (T i)]
    {f : ∀ i,T i → Menu (D i)}
    {Y U : ∀ i,T i → ℚ} {q : ∀ i,V i → V i → ℚ}
    {M L B : ∀ i,Finset (T i)} {i₀ : ∀ i,T i}
    {r c t : I → ℚ}

open R65.Supply.Road
open Tempo (Chart Small tick_count trail trail_length minimum_set)
open R67.Parcel (Spec Device Posted listPrice)
open R67.Parcel.Dispatch (result Cut)
open R65.Supply.Net (allowanceRate)
open R65.Supply.Sale.Bucket R65.Supply.Sale.Dispatch
variable {bs : ∀ i, Boxes (T i)} {Z : ∀ i,Finset (V i × V i)} {v : ∀ i,V i × V i}
    {keyOf : ∀ i,Bucket.key (M i)} {opt : ∀ i,Option (Bucket.key (M i))}
variable {A A' : ∀ i,Sale.Prefix (g i) (f i) (S i)} {G : I → Type}
    [∀ i,QCode (G i)] {dev : ∀ i,R67.Parcel.Device (V i) (T i) (G i)} {l : ∀ i,List (G i)}
    {cut : ∀ i,R67.Parcel.Dispatch.Cut (G i) × V i} {w : ∀ i,G i}
variable {s : ∀ i,Road.Stamp (T i)} {u : ∀ i,V i} {num : I → ℕ} {C : Dial}
    {job : ∀ i,Job (V i) (T i)} {bag : ∀ i,List (Job (V i) (T i))}
    {item : ∀ i,Spec (V i) (T i)} {z : ∀ i,Frame (g i) (f i) (S i)}

open R67.Parcel (Supplied)
variable {w₀ : ∀ i,Train (g i) (f i)}
omit [∀ i,DecidableEq (V i)] [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)] in
theorem wagon (h : Ready m x w₀) :
    Ready m x (fun i => (w₀ i).data) := h
omit [∀ i,DecidableEq (V i)] [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)] in
theorem stock (h : Ready m x w₀) :
    Ready m x (fun i => (w₀ i).stock) := (wagon h).proj2.proj2
omit [∀ i,DecidableEq (V i)] [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)] in
theorem train (hz : Ready m x Z) (hs : Ready m x S) (hw : Ready m x A) :
    Ready m x (fun i => (⟨Z i,S i,A i⟩:Train (g i) (f i))) :=
  hz.zip (hs.zip hw)

theorem fleet (hg : Given m x g) (f : ∀ i,T i → Menu (D i)) (hm : Ready m x M) :
    Capped m x (fun i (w : Train (g i) (f i)) => Train.Sound (M i) w) := by
  have ha := (hm.productSet hg.names.option).subsets
  apply ((Capped.field (hg.points.universeProd hg.points)).pair ((Capped.field hg.points).pair
    ((Capped.field hg.edges).pair (hm.subsets.pair ha)))).ofCode
      (f:=fun _ => Train.data) (fun _ _ => rfl)
  intro i w h
  refine ⟨trivial,trivial,trivial,h.2,?_⟩
  intro v hv
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
  exact mem_product.mpr ⟨h.2 ht,mem_univ _⟩

namespace Controller
variable (h : Controller m x g f Y U C) (hm : Ready m x M)
include h hm

theorem highest (hz : Ready m x Z) (he : ∀ i,(Z i).Nonempty) :
    Ready m x (fun i => Dispatch.highest
      (Dispatch.weight (g i) (f i) (Y i) (U i) C (M i)) (Z i) (he i)) := by
  have hv := Cost.weight h.graph h.pouch h.rates h.prizes C hm
  apply hz.serial.cheapest _ (hz.serial.head fun i => by simp [(he i).ne_empty])
  exact fun ⦃_ _ _⦄ r v ht => (hv r v ht).negate

theorem turn (hy : ∀ i,∀ t ∈ M i,0 < Y i t)
    (hc : ∀ i,Clean (g i) (f i) (Y i) (U i) C (M i))
    (hw : Ready m x w₀) (hh : ∀ i,Train.Sound (M i) (w₀ i)) :
    Ready m x (fun i => Train.turn (Y i) (U i) C (M i) (w₀ i)) := by
  have hl : Ready m x (fun i => (w₀ i).left) := (wagon hw).proj1
  have hr : Ready m x (fun i => (w₀ i).roots) := (wagon hw).proj2.proj1
  apply hl.inhabited.branch
  · intro J j y r he
    have h₁ := h.via r
    have ht := hw.via r
    have ha := hl.via r
    have hb := hr.via r
    have hv := h₁.highest (hm.via r) ha he
    have hd := h₁.departure (hm.via r) hb (stock ht) (fun i => (hh _).2) hv
      (fun i => (hh (j i)).1 _ (highest_ok _ _ (he i)).1)
      (fun _ => hy _) (fun _ => hc _)
    exact (train (ha.erase hv) (hv.proj1.insert hb) hd).change
      fun i => by rw [Train.turn,dite_eq_left (he i)]
  exact fun r he => (hw.via r).change fun i => by rw [Train.turn,dite_eq_right (he i)]

theorem delivery (hy : ∀ i,∀ t ∈ M i,0 < Y i t)
    (hc : ∀ i,Clean (g i) (f i) (Y i) (U i) C (M i))
    (hz : Ready m x Z) (hj : ∀ i,Supplied (g i) univ (Z i)) :
    Ready m x (fun i => Road.delivery (Dispatch.loads (g i) (f i) (Y i) (U i) C (M i) (Z i))) := by
  have hw : Ready m x (fun i => Train.zero (g i) (f i) (Z i)) :=
    train hz (Ready.vac m x V) (beginHere _ _ _ _ _)
  have hu := (fleet h.graph f hm).cycle (f:=fun i => Train.turn (Y i) (U i) C (M i))
    hz.amount hw (fun i k _ => Train.turns (hy i) (hc i) ⟨hj i,empty_subset _⟩ k)
    (fun r _ he hh => (h.via r).turn (hm.via r) (fun _ => hy _) (fun _ => hc _) he hh)
  exact ((material (stock hu)).zip (redeemed (stock hu))).change fun _ => Train.loaded ..
end Controller
end
end R65.Supply.Cost