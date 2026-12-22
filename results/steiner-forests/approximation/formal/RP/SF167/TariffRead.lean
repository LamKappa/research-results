import RP.SF167.Descending
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical

variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H : Finset V}
    {L S T B A : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u : I → ℚ} {k h c s t b : ℚ}

variable {P : Prefix g a H} {J : Finset (V × V)} {q f : V × V → ℚ}

variable [Fintype E]

theorem Tariff.ship (d : Tariff g a u L q f) (hj : Supplied g univ J) :
    ∃ F S, S ⊆ L ∧ Supplied g F J ∧ (∀ i ∈ S, Known g a F i) ∧
      p*g.bill F - ∑ i ∈ S, u i ≤ ∑ e ∈ J, q e := by
  obtain ⟨_,R,_,_,hr,h1,h2⟩ := d.execute hj (Net.peak_nn f J) (fun _ he => Net.le_peak f he)
    (beginAt g a ∅) (empty_subset _)
  exact ⟨_,_,hr,h1,R.serve,by simpa [debit,groups,Net.spread,beginAt] using h2⟩

abbrev Posted (V : Type) := ℚ × (V → V → ℚ)
def Paid (g : Net V E D) (a : I → Pouch D) (u : I → ℚ) (S : Finset I) (r : Posted V) :=
  ∃ L ⊆ S, Desk g a u L r.1 r.2
def Tables (g : Net V E D) (a : I → Pouch D) (u : I → ℚ) (S : Finset I) (W : Finset (Posted V)) :=
  (0, direct g) ∈ W ∧ ∀ z ∈ W, Paid g a u S z

def listPrice (e : V × V) (r : Posted V) : ℚ := r.2 e.1 e.2 + 2*r.1
def bestOffer (g : Net V E D) (W : Finset (Posted V)) (e : V × V) :=
  if h : W.Nonempty then (W.exists_min_image (listPrice e) h).choose else (0,direct g)

def servicePrice (g : Net V E D) (W : Finset (Posted V)) (e : V × V) :=
  if g.walk univ e.1 e.2 then listPrice e (bestOffer g W e) else 0

variable {W : Finset (Posted V)} {r : Posted V}

theorem Paid.allow (hp : Paid g a u S r) (hs : S ⊆ L) :
    Paid g a u L r := by
  obtain ⟨A,h1,h2⟩ := hp
  exact ⟨A,h1.trans hs,h2⟩

namespace Tables
variable (h0 : Tables g a u S W)
include h0

theorem best (e : V × V) :
    Paid g a u S (bestOffer g W e) ∧
    ∀ r ∈ W, listPrice e (bestOffer g W e) ≤ listPrice e r := by
  have hn : W.Nonempty := ⟨_,h0.1⟩
  rw [bestOffer,dite_eq_left hn]
  exact ⟨h0.2 _ (W.exists_min_image (listPrice e) hn).choose_spec.1,
    (W.exists_min_image (listPrice e) hn).choose_spec.2⟩

theorem tariff : Tariff g a u S (servicePrice g W) (fun e => (bestOffer g W e).1) := by
  constructor
  · intro e
    obtain ⟨_,_,hh⟩ := (h0.best e).1
    exact hh.fee
  · intro e
    obtain ⟨_,_,hh⟩ := (h0.best e).1
    unfold servicePrice
    split
    next hw => exact add_nonneg (hh.nonneg _ _ hw) (mul_nonneg (by norm_num) hh.fee)
    exact le_rfl
  intro e hw H P hx
  obtain ⟨_,hL,hh⟩ := (h0.best e).1
  obtain ⟨Q,hq,he⟩ := hh.ship H _ _ hw P hx
  refine ⟨Q,hq.allow hL,?_⟩
  rw [servicePrice,ite_eq_left hw,listPrice,add_sub_cancel_right]
  exact he

theorem backup {e : V × V} (h : Link g e.1 e.2 c) :
    servicePrice g W e ≤ c := by
  rw [servicePrice,ite_eq_left h.reachable]
  exact ((h0.best e).2 _ h0.1).trans (by simpa [listPrice] using direct_le h)

theorem use {e : V × V} (he : g.walk univ e.1 e.2) (hr : r ∈ W) :
    servicePrice g W e ≤ r.2 e.1 e.2 + 2*r.1 := by
  rw [servicePrice,ite_eq_left he]
  exact (h0.best e).2 _ hr

end Tables

end
end R67.Parcel
