import RP.SF167.Packets
namespace R67.Parcel
open Finset Port
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [DecidableEq E] {g : Net V E D} {P F : Finset E} {h : History E}
  {A : Finset D} {H S T B L : Finset (Mask D)} {i j : Mask D} {d : D}
  {f : Mask D → Pouch D} {n t : ℕ} {u v : Prices D} {r : ℚ}

open Net.Band
open Sweep

variable [Fintype E] {x y : V} {b : ListOf D}
def closeBy (g : Net V E D) (x y : V) (c : ℚ) :=
   Net.Band.Desk.can g univ x y ∧ direct g x y ≤ p*c
instance closeDecide (g : Net V E D) (x y : V) (c : ℚ) :
    Decidable (closeBy g x y c) := by unfold closeBy;infer_instance

omit [Fintype D] [DecidableEq D] in
theorem closeBy_iff : closeBy g x y r ↔ g.within x y r := by
  rw [closeBy,Net.Band.Desk.can_test]
  constructor
  · rintro ⟨h1,h2⟩
    obtain ⟨F,hF,he⟩ := direct_link h1
    exact ⟨F,hF,le_of_mul_le_mul_left (he.trans h2) p_pos⟩
  exact fun hw => ⟨hw.raw,direct_le hw.link⟩

def close (g : Net V E D) (f : Mask D → Pouch D) (i : Mask D) (c : ℚ) :=
  ∀ x z : Net.Arm,closeBy g (g.endsAt f (i,x)) (g.endsAt f (i,z)) c
instance shortDec (g : Net V E D) (f : Mask D → Pouch D) (i : Mask D) (c : ℚ) :
    Decidable (close g f i c) := by unfold close;infer_instance

def ListOf.near (g : Net V E D) (P : Finset E) (h : History E) (b : ListOf D) (r : ℚ) :=
  ∀ i ∈ b.enabled,∀ x z : Net.Arm,(prepaid g P).within (g.endsAt b.packet (i,x))
    (g.endsAt b.packet (i,z)) (r*g.publicTime P h i)

omit [DecidableEq D] [Fintype E] in
theorem ListOf.near.mono (he : b.near g P h r) {r' : ℚ} (hr : r ≤ r') :
    b.near g P h r' := fun i hi x z => (he i hi x z).mono
      (mul_le_mul_of_nonneg_right hr (g.public_nn ..))

omit [DecidableEq D] [Fintype E] in
theorem ListOf.near.primary (he : b.near g P h r) :
    (b.primary g P h).near g P h r := by
  intro i hi x z
  exact he i (mem_filter.mp hi).1 (center,x.2) (center,z.2)

def filterBy (g : Net V E D) (P : Finset E) (h : History E) (r : ℚ) (b : ListOf D) : ListOf D :=
  ⟨b.enabled.filter fun i => close (prepaid g P) b.packet i (r*g.publicTime P h i),b.packet⟩

omit [DecidableEq D] in
theorem accepted : i ∈ (filterBy g P h r b).enabled ↔
    i ∈ b.enabled ∧ ∀ x z : Net.Arm,(prepaid g P).within (g.endsAt b.packet (i,x))
      (g.endsAt b.packet (i,z)) (r*g.publicTime P h i) := by
  simp only [filterBy,mem_filter,close,closeBy_iff]
  rfl
omit [DecidableEq D] in
theorem checked_distance (g : Net V E D) (P : Finset E) (h : History E) (r : ℚ) (b : ListOf D) :
    (filterBy g P h r b).near g P h r :=
  fun _ hi => (accepted.mp hi).2

theorem filter_law (hb : Law g P h b) : Law g P h (filterBy g P h r b) :=
  ⟨(filter_subset ..).trans hb.listed,
   fun _ hs => hb.all _ (hs.trans (filter_subset ..)), fun i hi => hb.marks i (mem_filter.mp hi).1⟩

open Tickets (Page)
variable [QCode D] {j₀ : ℕ} {z : Page (Mask D) D}
def realList (g : Net V E D) (P : Finset E) (h : History E) (j : ℕ) (d : D)
    (z : Page (Mask D) D) :=
  filterBy g P h (limitAt (indexAt j)) (display g P h (indexAt j) z d)

theorem actual_list (hh : g.Progress P g.cost h) (hj : j₀<visits) (d : D)
    (hz : z ∈ sheets g P h (indexAt j₀)) :
    let b := realList g P h j₀ d z
    Law g P h b ∧ b.near g P h (limitAt (indexAt j₀)) ∧
     b.enabled ⊆ Badge.displayed g P h (indexAt j₀) ∧
     ∀ i ∈ b.enabled,(b.packet i).items.card ≤ Badge.quota periods (indexAt j₀) := by
  obtain ⟨h1,h2,h3⟩ := display_rules hh hj hz d
  exact ⟨filter_law h1,checked_distance g P h _ _,(filter_subset ..).trans h2,
    fun i hi => (h3 _ (mem_filter.mp hi).1).2⟩
end
end R67.Parcel
