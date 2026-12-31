import RP.SF165.Rate.LocalCharge.Panel

/-! A non-cap row carrying the selected packet name is ordinary.
Its actual incident arc carries the root's notification. -/
namespace R65.Rate.LocalCharge
noncomputable section
open R67 R67.Era R67.Era.Season Finset R67.Era.Season.Scene R65.Ledger
open R67.Era.Season.Scene.Brief (otherBasic realUse)
open R67.Guard (clip)
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {Y : ℚ} {T : Finset (Era V E)} {r : Era V E} {o o' o'' : Occ V E}
    {U U' U'' J : Finset V} {i j k : Mask D} {d : D}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {L : Supply.ListOf D} {s₀ : Mask D → ℚ} {τ : ℚ}
    {b : Finset V → Stop.Crown V} {key : Mask D → D}
    {z : Mask D → Rate.Action} {c : Ledger.Card D} {R : Finset D}
    {A : Finset (Finset V)}


omit tune in
theorem notified_eligible {t : Kind} {a : Action}
    (ho : t.pr=false) (hk : t ≠ .capOrd) (hn : a.notify=true) :
    a.toSignal.eligible t=true := by
  cases t <;> simp_all [Signal.eligible,Kind.pr,Kind.low]

variable [Fintype E] [QCode V] [QCode E] [QCode D] {Z : Finset (TrialID V E)}
    (M : Ledger.Round a Z b key L s₀ τ z)
    (HJ : Rebate.Hold g P F h T J) (HP : Rebate.Fav g P F h T J)
    (W : Ledger.Model a R L s₀ τ z J c)

include M HJ HP W in
theorem panel : Panel a R L s₀ z J c := by
  refine ⟨HJ,HP,⟨_,M.permit HJ⟩,fun _ hi =>
      (M.prices _ (mem_filter.mp (mem_erase.mp hi).2).1).1,W.diagram,W.funds,?_,?_⟩
  · exact fun ht => M.book.exposed.law.marks _ (upgrade_on M HJ ht).1 Supply.center
  intro i hi hu hd hk
  let H := finalMask g P F T J
  obtain ⟨hne,hm⟩ := mem_erase.mp hi
  have hl := (mem_filter.mp hm).1
  obtain ⟨h₀,h₁,_⟩ := upgrade_on M HJ hu
  have hh := M.book.exposed.law.marks _ h₀ Supply.center
  have hOrd : (kind g P h s₀ i).pr=false := by
    rw [kind_pr]
    apply Bool.eq_false_iff.mpr
    intro h'
    exact hh (pure_avoids a.clock a.history HJ HP hl hne h' _ hd)
  have ha : Ledger.arc g P h L H i :=
    .inr (.inr ⟨h₀,.inl ⟨_,Supply.Pouch.has _ Supply.center,hd⟩⟩)
  have hp := last_posted a.clock (Rebate.last a.clock HJ)
  exact notified_eligible hOrd hk ((M.terms.compatible H hp i hl ha).1 h₁)


end
end R65.Rate.LocalCharge
