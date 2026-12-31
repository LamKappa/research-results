import RP.SF167.HoldBack
namespace R67.Era.Season.Scene
open Finset Parcel
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    [tune : Precision] {a : Scene g P F h Y T} {cfg : Setup}
    {A : Price.Atlas} {i j z : Mask D} {J K U W C : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}
namespace Brief
variable (B : Brief a cfg A)
open Price (Stats Mode SlotType)
variable (R : Roots a B.v) {m : Mode}
variable {I : Finset (Mask D)} {primary : Bool} {run : Finset V → Bool}


def money (primary : Bool) (run : Finset V → Bool) (J : Finset V)
    (I : Finset (Mask D)) (b : Occ V E) :=
  let M := B.folder R primary run
  p*B.pending R (style primary run J) J I b + M.claimCost I J b.1 b.2 + M.missing J I b.2

theorem cash_parts (hb : b ∈ book g T) (primary : Bool) (run : Finset V → Bool)
    (J : Finset V) (I : Finset (Mask D)) :
    let l := B.folder R primary run
    let v := B.money R primary run J I b
    0≤v ∧ p*B.pending R (style primary run J) J I b ≤ v ∧
      l.missing J I b.2+l.claimCost I J b.1 b.2 ≤ v ∧ l.missing J I b.2 ≤ v := by
  intro M v
  obtain ⟨h₁,h₂⟩ := at_book.mp hb
  have hh := mul_nonneg p_pos.le (B.pending_pos R hb (style primary run J) J I)
  have hv := (M.claim_bound h₁ h₂ I J).1
  have hz := M.missing_nn J I b.2
  dsimp only [v,money,M] at *
  exact ⟨add_nonneg (add_nonneg hh hv) hz,by linarith only [hv,hz],
    by linarith only [hh],by linarith only [hh,hv]⟩

theorem single (hb : b ∈ book g T)
    (hs : I ⊆ B.chosen R (style primary run J) J)
    (he : ¬(B.folder R primary run).edgeCase J b.2)
    (hn : letter g b ∉ I)
    (hw : weight g (tree g P F J) b=1)
    (hq : primary=false → B.panel.hit B.sets (letter g b) → False) :
    p ≤ B.money R primary run J I b := by
  let D₀ := B.folder R primary run
  have h₀ := B.cash_parts R hb primary run J I
  by_cases h : p ≤ D₀.missing J I b.2
  · exact h.trans h₀.2.2.2
  obtain ⟨ht,hu⟩ := at_book.mp hb
  obtain ⟨i,hi,w,hf⟩ := D₀.through_user ht hu hw (fun _ h => D₀.unmarked he h) (lt_of_not_ge h)
  have hm := B.chosen_ok R (hs hi)
  cases primary
  · have heq := hm.2.2.1 rfl
    exact (hq rfl ⟨i,heq,B.menu.packet i w,Pouch.has ..,hf⟩).elim
  have hk : style true run J = .first := by
    cases hr : run J
    · exact (hm.2.2.2 (by simp [style,hr])).elim
    simp [style,hr]
  apply le_trans _ h₀.2.1
  rw [hk]
  have heq : i ≠ letter g b := fun h => hn (h ▸ hi)
  exact le_mul_of_one_le_right p_pos.le (B.outside R hb hi heq hf J)

theorem own_claim (hb : b ∈ book g T)
    (he : ¬(B.folder R primary run).edgeCase J b.2)
    (hi : letter g b ∈ B.chosen R (style primary run J) J) :
    p*B.income R (style primary run J) J b.2 ≤ B.money R primary run J I b := by
  let M := B.folder R primary run
  let m := style primary run J
  have h₀ := B.cash_parts R hb primary run J I
  by_cases hh : letter g b ∈ I
  · exact (mul_le_mul_of_nonneg_left (B.reserved R hb m J hh) p_pos.le).trans h₀.2.1
  by_cases hn : weight g F b≤2
  · obtain ⟨ht,hu⟩ := at_book.mp hb
    have h₁ := M.covered_sources ht hu (mem_filter.mp hi).2.1.1 hn hi hh he
    have he' : M.slope J b.2 = p*B.income R m J b.2 := ite_eq_left hi
    exact he'.symm.trans_le (h₁.trans h₀.2.2.1)
  have h₂ : B.band R J b.2=.many := by
    unfold band classify
    unfold weight at hn
    split_ifs <;> first | omega | rfl
  have hx := (B.bounded R (listed a.clock hb) J m).2
  rw [h₂] at hx
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos p_pos.le hx) h₀.1
end Brief
end
end R67.Era.Season.Scene
