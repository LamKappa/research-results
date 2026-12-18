import RP.Ticket.Schedule
namespace Tickets
open Finset
variable {I D : Type} [DecidableEq I] [QCode I] [DecidableEq D] [QCode D]
  {A X S : Finset I} {Y : Finset D} {f : D → Finset I} {t : Selection I}
  {d : D} {i : I} {k m : ℕ}

/-- One concrete input ID per distinct support. It is important that no new
synthetic test name is returned when lifting a residual set. -/
def first (Y : Finset D) (f : D → Finset I) (X : Finset I) :=
  ((Y.filter fun d => f d = X).serial.take 1).toFinset

omit [QCode I] in
theorem first_one (Y : Finset D) (f : D → Finset I) (X : Finset I) :
    (first Y f X).card ≤ 1 :=
  by unfold first; cases (Y.filter fun d => f d = X).serial <;> simp

omit [QCode I] in
theorem first_in (hd : d ∈ first Y f X) : d ∈ Y ∧ f d=X := by
  exact mem_filter.mp (mem_serial.mp (List.mem_of_mem_take (List.mem_toFinset.mp hd)))

omit [QCode I] in
theorem first_has (hx : X ∈ Y.image f) : (first Y f X).Nonempty := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
  let s := Y.filter fun j => f j=f d
  have hn : d ∈ s.serial := mem_serial.mpr (mem_filter.mpr ⟨hd,rfl⟩)
  change (s.serial.take 1).toFinset.Nonempty
  cases hh : s.serial with
  | nil => simp [hh] at hn
  | cons a l => exact ⟨a, by simp⟩

def channel (Y : Finset D) (f : D → Finset I) (t : Selection I) (i : I) :=
  (t.tests i).biUnion (first Y f)

omit [QCode I] in
theorem request_bound (hu : Useful A (Y.image f) t k) (hi : i ∈ t.kept) :
    (channel Y f t i).card ≤ k := by
  refine (card_biUnion_le_card_mul _ _ 1 (fun _ _ => first_one ..)).trans ?_
  rw [mul_one]
  exact hu.size i hi

omit [QCode I] in
theorem request_member (hu : Useful A (Y.image f) t k) (hi : i ∈ t.kept)
    (hd : d ∈ channel Y f t i) : d ∈ Y ∧ i ∈ f d := by
  obtain ⟨X,hx,h⟩ := mem_biUnion.mp hd
  obtain ⟨hy,rfl⟩ := first_in h
  exact ⟨hy,(hu.check i hi _ hx).2⟩

omit [QCode I] in
theorem decoded (hu : Useful A (Y.image f) t k) (hs : S ⊆ t.kept)
    {M : Type} [AddCommMonoid M] (g : I → M)
    (hoff : ∀ i, i ∉ S → g i=0)
    (h : ∀ d ∈ S.biUnion (channel Y f t), (∑ i ∈ f d,g i)=0) :
    ∀ d ∈ Y, (∑ i ∈ f d,g i)=0 := by
  have hL : ∀ i, i ∉ t.kept → g i=0 :=
    fun i hi => hoff _ (fun hi' => hi (hs hi'))
  have hR : ∀ i ∈ t.kept, g i ≠ 0 → ∀ X ∈ t.tests i, (∑ j ∈ X,g j)=0 := by
    intro i hi hg X hx
    have hi' : i ∈ S := Classical.byContradiction fun he => hg (hoff _ he)
    obtain ⟨d,hd⟩ := first_has (hu.check _ hi _ hx).1
    rw [← (first_in hd).2]
    exact h d (mem_biUnion.mpr ⟨_,hi',mem_biUnion.mpr ⟨X,hx,hd⟩⟩)
  exact fun d hd => hu.sees M g hL hR _ (mem_image_of_mem _ hd)

end Tickets
