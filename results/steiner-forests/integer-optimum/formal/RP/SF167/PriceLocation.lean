import RP.SF167.Direct
namespace R67.Pricing
open Finset Price
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P : Finset E} {h : History E}
    {s t : Mask D → ℚ} {i : Mask D}
    (T : Atlas) (hh : g.Progress P g.cost h) (q : Display g P h)
    (hs : announced g P h s) (ht : announced g P h t)
    (he : ∀ i∈g.labels P h,s i=t i)


include he
omit [DecidableEq D] in
theorem same_score :
    (display hh q hs).score T=(display hh q ht).score T := by
  funext A
  apply sum_congr rfl
  intro i hi
  simp only [Board.term,Board.leftPrice,Board.rightCost,Board.base,Board.hit,display,he i hi]
  by_cases hn : ∃ j ∈ A, ∃ d ∈ q.names j,i d≠0 <;>
    simp only [hn,ite_true,ite_false]
  rfl

omit [DecidableEq D] in
theorem same_producers :
    (display hh q hs).choose T=(display hh q ht).choose T := by
  have hx := same_score T hh q hs ht he
  unfold Board.choose Board.winners
  rw [hx]
  rfl

omit [DecidableEq D] in
theorem same_notice :
    (display hh q hs).told T ((display hh q hs).choose T) i ↔
      (display hh q ht).told T ((display hh q ht).choose T) i := by
  have eq₀ (j) (hj : j∈(display hh q ht).choose T) :
      (display hh q hs).base T j=(display hh q ht).base T j := by
    have h' := he j (q.valid _ (((display hh q ht).optimal T).1 hj))
    simp only [Board.base,display,h']
  rw [same_producers T hh q hs ht he]
  constructor
  · rintro ⟨j,⟨hj,hg⟩,hv⟩
    exact ⟨j,⟨hj,by rw [←eq₀ j hj];exact hg⟩,hv⟩
  rintro ⟨j,⟨hj,hg⟩,hv⟩
  exact ⟨j,⟨hj,by rw [eq₀ j hj];exact hg⟩,hv⟩

omit [DecidableEq D] in
theorem same_cell (hi : i∈g.labels P h) :
    (display hh q hs).act T ((display hh q hs).choose T) i =
    (display hh q ht).act T ((display hh q ht).choose T) i := by
  have hu : (display hh q hs).kind T ((display hh q hs).choose T) i =
      (display hh q ht).kind T ((display hh q ht).choose T) i := by
    simp only [Board.kind,same_notice T hh q hs ht he]
    simp only [display,he i hi]
    rfl
  rw [Board.act,Board.act,hu,same_producers T hh q hs ht he]
  change (Price.read T _ (s i) _).read _ = (Price.read T _ (t i) _).read _
  rw [he i hi];rfl

omit [DecidableEq D] in
theorem agree : announced g P h s ↔ announced g P h t :=
  ⟨fun h i hi => he i hi ▸ h i hi,fun h i hi => (he i hi).symm ▸ h i hi⟩

omit [DecidableEq D] in
theorem level_same (B : Panel g P h) (hi : i∈g.labels P h) :
    B.level hh T s i=B.level hh T t i := by
  by_cases h₀ : announced g P h s
  · have h₁ := (agree he).mp h₀
    rw [Panel.level,Panel.level,dite_eq_left h₀,dite_eq_left h₁]
    unfold Panel.avg
    apply congrArg
    funext k
    exact congrArg Action.v (same_cell T hh _ h₀ h₁ he hi)
  simp only [Panel.level,dite_eq_right h₀,dite_eq_right (mt (agree he).mpr h₀)]

omit [DecidableEq D] in
theorem unit_cost : Parcel.face g P h s=Parcel.face g P h t := by
  funext i
  by_cases hi : i∈g.labels P h
  · rw [Parcel.face,Parcel.face,he i hi]
  have hz : g.publicTime P h i=0 := le_antisymm
    (le_of_not_gt (fun h => hi (Net.exposure_iff.mp h))) (g.public_nn ..)
  simp [Parcel.face,hz]
theorem repeated [Fintype E] [QCode E] [QCode D] [QCode V] (M : Setup) (d : D) (τ : ℚ) :
    Parcel.winners g P h M d s τ=Parcel.winners g P h M d t τ := by
  have hx := unit_cost he
  have h₁ : Parcel.prizes g P h s τ=Parcel.prizes g P h t τ := by
    funext z;rw [Parcel.prizes,Parcel.prizes,hx]
  have h₂ : Parcel.acceptedSale g P h s τ=Parcel.acceptedSale g P h t τ := by
    funext z;rw [Parcel.acceptedSale,Parcel.acceptedSale];simp only [Parcel.billed,hx]
  rw [Parcel.winners,Parcel.winners,h₁,h₂]

end
end R67.Pricing
