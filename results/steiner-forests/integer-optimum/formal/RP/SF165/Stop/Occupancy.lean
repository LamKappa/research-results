import RP.SF165.Stop.Qualify

/-! Bound all directed qualifications together, with each physical
port counted at most once. Only surviving clipped owners need to be
charged. A simultaneous group has at most one current head. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G R T K L H : Finset E} {i j e : E}
    {U W A B S X Y : Finset V} {x y z v : V} {p : V → ℚ} {rank : V → ℕ}
    {t b : ℚ} {o : Exposure} {a : Finset V → Crown V}

variable {w : E → ℚ} {m : Mesh} {n l : ℕ}

namespace Layer

def standby (g : Net V E D) (F : Finset E) (a : Finset V → Crown V) (m : Mesh) (n : ℕ) :=
  (g.parts F).filter fun U => m.time n < (a U).s

def office (g : Net V E D) (F : Finset E) (a : Finset V → Crown V) (m : Mesh) (n : ℕ) :=
  (standby g F a m n).filter fun U => m.time n < (a U).lead

def openSeat (g : Net V E D) (F : Finset E) (a : Finset V → Crown V) (m : Mesh) (n : ℕ) :=
  (g.parts F).filter fun U => (a U).lead ≤ m.time n ∧ m.time n < (a U).s

theorem capacity (g : Net V E D) (F : Finset E) (a : Finset V → Crown V)
    (m : Mesh) (n : ℕ) :
    (office g F a m n).card + (openSeat g F a m n).card = (standby g F a m n).card := by
  have he : openSeat g F a m n = (standby g F a m n).filter
      (fun U => ¬m.time n < (a U).lead) := by
    ext U
    simp [openSeat,standby,and_comm,and_left_comm]
  rw [he]
  exact card_filter_add_card_filter_not _

theorem occupancy (g : Net V E D) (F : Finset E) (a : Finset V → Crown V)
    (m : Mesh) (n : ℕ) :
    g.spread F (wide g F a m n) = (standby g F a m n).card := by
  apply congrArg card
  ext U
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨g.mem_parts ..,(mem_filter.mp hu).2⟩
  intro h
  obtain ⟨hu,ht⟩ := mem_filter.mp h
  obtain ⟨x,hx⟩ := g.nonempty_part hu
  have he := ((g.eq_of_in_part hu x).mp hx).symm
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,by rwa [he]⟩,he⟩

variable (h : Field g N F K p rank a t o w m)
include h

theorem office_bound (n : ℕ) :
    (office g F a m n).card ≤ g.spread (F ∪ present g K m n) (wide g F a m n) := by
  let f (U) := g.block (F ∪ present g K m n) (a U).v
  have hi (U) (hu : U ∈ office g F a m n) :
      U ∈ g.parts F ∧ (a U).v ∈ wide g F a m n ∧ m.time (n+1) ≤ (a U).lead := by
    obtain ⟨hh,h₃⟩ := mem_filter.mp hu
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hh
    have he := (g.eq_of_in_part h₁ _).mp (h.root h₁).1
    exact ⟨h₁,mem_filter.mpr ⟨mem_univ _,by rwa [← he]⟩,
      (Mesh.crossing (h.lead _ h₁).1).mp h₃⟩
  have hinj : Set.InjOn f (office g F a m n) := by
    intro U hU W hW he
    by_contra hn
    obtain ⟨hu,_,ht⟩ := hi U hU
    obtain ⟨hw,_,ht'⟩ := hi W hW
    apply h.unique U hu W hw hn
    refine ⟨_,(h.root hu).1,_,(h.root hw).1,g.lift_walk (g.block_eq.mp he) ?_⟩
    apply union_subset_union (Subset.refl _)
    exact fun _ hv => mem_filter.mpr ⟨(mem_filter.mp hv).1,
      (mem_filter.mp hv).2.trans_le (le_min ht ht')⟩
  rw [← card_image_of_injOn hinj]
  apply card_le_card
  intro U hu
  obtain ⟨W,hw,rfl⟩ := mem_image.mp hu
  exact mem_image.mpr ⟨_,(hi _ hw).2.1,rfl⟩

variable [QCode V]
theorem qualification_bound (n : ℕ) :
    (availableAt g F K p a m n).card ≤ (openSeat g F a m n).card := by
  let H := present g K m n
  let R := sparse g F a m n
  let X := wide g F a m n
  have he (v) (hv : v ∈ X) : ∃ y ∈ X, ¬eligible g F K p a m n y ∧
      g.walk (R ∪ H) v y := by
    let S := X.filter fun x => g.walk (R ∪ H) v x
    obtain ⟨y,hy,hmax⟩ := exists_max_image S (fun i => order p a (g.block F i))
      ⟨v,mem_filter.mpr ⟨hv,g.walk_self ..⟩⟩
    obtain ⟨hy',hw⟩ := mem_filter.mp hy
    refine ⟨y,hy',?_,hw⟩
    rintro ⟨z,hz,hz',hyz⟩
    exact hz'.not_ge (hmax z (mem_filter.mpr ⟨hz,g.walk_trans hw hyz⟩))
  have hs : H ⊆ K := present_sub ..
  have hl := Rank.massive (g.forest_sub h.forest (union_subset_union (Subset.refl F) hs))
    (h.separate.mono_right hs) (show R ⊆ F from filter_subset _ _)
    (no_link g F a m n) he
  have hb := office_bound h n
  have hr := capacity g F a m n
  rw [occupancy] at hl
  change (availableAt g F K p a m n).card + g.spread (F ∪ present g K m n)
    (wide g F a m n) ≤ _ at hl
  omega

end Layer

end
end R65.Stop
