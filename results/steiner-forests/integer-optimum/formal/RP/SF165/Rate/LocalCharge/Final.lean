import RP.SF165.Rate.LocalCharge.Source
import RP.SF165.Rate.LocalCharge.PairE
import RP.SF165.Rate.LocalCharge.Triple

/-! All cardinalities of a genuine minimal side, including an arbitrary
finite number of positions. The one card and the row price function
are fixed before the side is selected. -/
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


namespace Panel
variable (C : Panel a R L s₀ z J c)
include C

theorem covered (hr : r ∈ T) (ha : A ⊆ g.active r.old)
    (hb : ∀ U ∈ A,a.normal r U ∧ owners g P F (word g U)={J})
    (hs : Rebate.Short g A (finalMask g P F T J)) :
    finalRate a z J ≤ ∑ U ∈ A,amount a R L s₀ z J c ⟨r,U⟩ := by
  obtain ⟨d,hd⟩ := last_named (Rebate.last a.clock C.hold)
  have hp := card_pos.mpr (has_family hs (fun h => hd (congrFun h d)))
  have eq := hs.1
  by_cases h₁ : A.card=1
  · obtain ⟨U,hU⟩ := card_eq_one.mp h₁
    rw [hU,sum_singleton] at eq ⊢
    exact (root_paid (o:=⟨r,U⟩) eq).ge
  have hn : 1<A.card := by omega
  have ht {U} (hu : U ∈ A) := C.attendee hr ha hb hs hn hu
  by_cases h₂ : A.card=2
  · obtain ⟨U,V,huv,h⟩ := card_eq_two.mp h₂
    rw [h,sum_pair huv] at eq ⊢
    exact C.pair (ht (U:=U) (by rw [h];simp)) (ht (U:=V) (by rw [h];simp)) eq
  by_cases h₃ : A.card=3
  · obtain ⟨U,V,W,huv,huw,hvw,h⟩ := card_eq_three.mp h₃
    rw [h,sum_insert (by simp [huv,huw]),sum_pair hvw] at eq ⊢
    exact C.three (ht (U:=U) (by rw [h];simp)) (ht (U:=V) (by rw [h];simp))
      (ht (U:=W) (by rw [h];simp)) eq
  have hl := sum_le_sum (s:=A) fun _ hu => C.guaranteed (ht hu).toEntry
  rw [sum_const,nsmul_eq_mul] at hl
  have h₄ : (4:ℚ) ≤ A.card := by exact_mod_cast (show 4≤A.card by omega)
  linarith only [C.root,hl,mul_le_mul_of_nonneg_right h₄ C.bound.low]

theorem verified : Ledger.Instant a R L s₀ z J c :=
  ⟨fun _ ho hi => C.nn ho hi,
   fun _ hr _ hu hm _ _ hx => C.mark_suffices hr hu hm hx,
   fun _ hr _ _ ha hb hs => C.covered hr ha hb hs⟩

end Panel

variable [Fintype E] [QCode V] [QCode E] [QCode D] {Z : Finset (TrialID V E)}

theorem instant (M : Ledger.Round a Z b key L s₀ τ z) (N : Registers a)
    (HJ : Rebate.Hold g P F h T J) (HP : Rebate.Fav g P F h T J)
    (W : Ledger.Model a (N.names J) L s₀ τ z J c) :
    Ledger.Instant a (N.names J) L s₀ z J c :=
  (panel M HJ HP W).verified

end
end R65.Rate.LocalCharge
