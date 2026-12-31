import RP.SF165.Ledger.Triple
import RP.SF165.Ledger.Anchor

/-! Jointly verify both directions on every row, not just the rows which
happen to become designated. This uses no ordering of the boundary classes. -/
namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset R67.Guard
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E}
    {U W J C : Finset V} {i j : Mask D} {d : D}
    [tune : Season.Precision] (a : Season.Scene g P F h Y T)

def Tested (F : Finset E) (s : E → Mask D) (R : Finset D) (H i : Mask D) :=
  Test.Exact F s R H (H+i) ∧ Test.Exact F s R i (H+i)

theorem pricePair {H : Mask D} (hh : H ∈ a.pureWords J) (hi : i ∈ a.pureWords J)
    (hne : i ≠ H) :
    ∃ S : Finset D,S.card ≤ 12 ∧ Test.Named g P F J S ∧
      Tested F a.paths (a.pivot J ∪ S) H i := by
  have he := distinct a hh hi (Ne.symm hne)
  have h₁ := active a hh
  have h₂ := active a hi
  have h₃ := flag_split he
  have h₄ : Test.differ (a.pivot J) H (H+i) := by rw [add_comm];exact side h₂ _
  exact Test.joint a.minimal a.routing (on_owner a hh) (on_owner a hi)
    (local_sum a hh hi) h₁ h₂ h₃ h₄ (side h₁ _) rfl

structure NamedAt (a : Season.Scene g P F h Y T) (J : Finset V) (R : Finset D) : Prop where
  sub : a.pivot J ⊆ R
  card : R.card ≤ 25*a.cap J
  localIds : Test.Named g P F J R
  checks : ∀ i ∈ a.pureWords J,i ≠ finalMask g P F T J →
    Tested F a.paths R (finalMask g P F T J) i

theorem all_tests (hp : LastSeat g P F T J) : ∃ R,NamedAt a J R := by
  let H := finalMask g P F T J
  let I := (a.pureWords J).erase H
  have test (i) (hi : i ∈ I) := pricePair a (basic_last a hp)
    (mem_erase.mp hi).2 (mem_erase.mp hi).1
  choose! f hf₁ hf₂ hf₃ using test
  let R := a.pivot J ∪ I.biUnion f
  refine ⟨R,subset_union_left,?_,?_,?_⟩
  · have he := card_biUnion_le_card_mul I f 12 hf₁
    have hu : I.card ≤ 2*a.cap J := (card_le_card (erase_subset ..)).trans (Sizes.basic_bound a J)
    have hn := (a.basis J).length
    exact (card_union_le ..).trans (by omega)
  · intro d hd
    rcases mem_union.mp hd with h|h
    · exact (a.basis _).owns _ h
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp h
    exact hf₂ _ hi _ hm
  · intro i hi hn
    have hI : i ∈ I := mem_erase.mpr ⟨hn,hi⟩
    have hs : a.pivot J ∪ f i ⊆ R :=
      union_subset_union (Subset.refl _) (fun _ h => mem_biUnion.mpr ⟨i,hI,h⟩)
    exact ⟨Test.enlarge (hf₃ i hI).1 hs,Test.enlarge (hf₃ i hI).2 hs⟩

structure Registers (a : Season.Scene g P F h Y T) where
  names : Finset V → Finset D
  sub : ∀ J,a.pivot J ⊆ names J
  bound : ∀ J,(names J).card ≤ 25*a.cap J
  owner : ∀ J,Test.Named g P F J (names J)
  prepared : ∀ J,LastSeat g P F T J → NamedAt a J (names J)

theorem registers : Nonempty (Registers a) := by
  have hex (J : Finset V) : ∃ R, a.pivot J ⊆ R ∧ R.card ≤ 25*a.cap J ∧
      Test.Named g P F J R ∧ (LastSeat g P F T J → NamedAt a J R) := by
    by_cases hp : LastSeat g P F T J
    · obtain ⟨R,hR⟩ := all_tests a hp
      exact ⟨R,hR.sub,hR.card,hR.localIds,fun _ => hR⟩
    have hh := (a.basis J).length
    exact ⟨a.pivot J,Subset.refl _,by omega,(a.basis J).owns,fun h => (hp h).elim⟩
  choose R h₀ h₁ h₂ h₃ using hex
  exact ⟨⟨R,h₀,h₁,h₂,h₃⟩⟩

end
end R65.Ledger
