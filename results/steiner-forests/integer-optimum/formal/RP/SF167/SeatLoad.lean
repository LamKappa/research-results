import RP.SF167.OwnerChambers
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


def nc (g : Net V E D) (P F : Finset E) (b : Occ V E) :=
  (owners g P F (letter g b)).card
def mixed (g : Net V E D) (P F : Finset E) (i : Mask D) :=
  1 < (owners g P F i).card
def low (g : Net V E D) (P F : Finset E) (t : Era V E) (J : Finset V) :=
  count g P F t J=2
def standard (a : Scene g P F h Y T) (b : Occ V E) := a.normal b.1 b.2
def principal (a : Scene g P F h Y T) (b : Occ V E) (J : Finset V) :=
  if standard a b then
    if low g P F b.1 J then Price.a/(nc g P F b:ℚ)
    else 2*Price.a/(3*(nc g P F b:ℚ))
  else 0
def bonusFor (J : Finset V) (b : Occ V E) :=
  if low g P F b.1 J then (B.phase J).positive
  else if standard a b then 2*(B.phase J).positive/3 else 0

def obligation (J : Finset V) (b : Occ V E) := principal a b J+B.bonusFor J b

def claim (b : Occ V E) :=
  if mixed g P F (letter g b) then
    (∑ J ∈ owners g P F (letter g b),B.obligation J b) else 0
def requestAt (J : Finset V) (b : Occ V E) :=
  if mixed g P F (letter g b) then B.obligation J b else B.pureSlot J b

def load (J : Finset V) (t : Era V E) :=
  ∑ U ∈ traffic g P F t J,B.requestAt J ⟨t,U⟩
def leakage (_a : Scene g P F h Y T) (t : Era V E) (J : Finset V) :=
  if privateTime g P F t J ∧ low g P F t J ∧ ¬chosenLast g P F h T J then 2*Price.a else 0

theorem position_nn (b : Occ V E) (J : Finset V) : 0≤B.obligation J b := by
  have hv := (B.timing J).pos
  have hh := Price.g0
  unfold obligation principal bonusFor
  split_ifs <;> positivity
theorem owed_nn (b : Occ V E) : 0≤B.claim b := by
  unfold claim
  split
  · exact sum_nonneg fun _ _ => B.position_nn ..
  exact le_rfl
theorem cost_nn (J : Finset V) (b : Occ V E) : 0≤B.requestAt J b := by
  unfold requestAt
  split
  · exact B.position_nn ..
  unfold pureSlot
  split
  · exact (B.seat_range ..).1
  exact le_rfl
omit [Fintype E] [DecidableEq D] in
theorem leak_nn (a : Scene g P F h Y T) (t : Era V E) (J) : 0 ≤ leakage a t J := by
  unfold leakage
  split
  · exact mul_nonneg (by norm_num) Price.g0.le
  exact le_rfl

omit [Fintype E] [DecidableEq D] tune in
theorem position_exclusive (hJ : J ∈ owners g P F i)
    (hn : ¬mixed g P F i) : owners g P F i={J} := by
  symm
  exact eq_of_subset_of_card_le (singleton_subset_iff.mpr hJ)
    ((le_of_not_gt hn).trans_eq (card_singleton J).symm)
omit [Fintype E] [DecidableEq D] tune in
theorem no_mix (ho : owners g P F i={J}) : ¬mixed g P F i := by simp [mixed,ho]

theorem charge_site {b : Occ V E}
    (hk : a.known (letter g b)) (ho : owners g P F (letter g b)={J}) :
    B.requestAt J b=B.seat J b := by
  have hp : letter g b ∈ g.labels P h := by
    have hn : J ∈ owners g P F (letter g b) := ho.symm ▸ mem_singleton_self _
    obtain ⟨q,hq,U,hu,he,_⟩ := hk J hn
    exact he ▸ appears_public a.clock hq hu
  have hb : letter g b ∈ a.pureWords J := mem_filter.mpr ⟨hp,⟨hk,by rw [ho,card_singleton]⟩,ho⟩
  rw [requestAt,ite_eq_right (no_mix ho),pureSlot,ite_eq_left hb]

omit [Fintype E] [DecidableEq D] in
theorem known_two (a : Scene g P F h Y T)
    (ht : t ∈ T) (hu : U ∈ traffic g P F t J)
    (ho : owners g P F (word g U)={J}) (h₂ : count g P F t J=2) : a.known (word g U) := by
  intro K hK
  have he : K=J := mem_singleton.mp (ho ▸ hK)
  subst K
  exact ⟨t,ht,U,(mem_filter.mp hu).1,rfl,h₂.trans_le (two_le.trans (a.low J))⟩

theorem cap_adjust (J) : B.adjust J ≤ Price.K :=
  (B.adjustment J).2.1.trans (B.timing J).cap
theorem two_paid (ht : t ∈ T) (hu : U ∈ traffic g P F t J) (h₂ : count g P F t J=2) :
    B.adjust J ≤ B.requestAt J ⟨t,U⟩ := by
  by_cases hm : mixed g P F (word g U)
  · have hl : low g P F t J := h₂
    have hu : 0≤principal a (⟨t,U⟩ : Occ V E) J := by
      unfold principal
      have := Price.g0
      split_ifs <;> positivity
    rw [requestAt,ite_eq_left (show mixed g P F (letter g (⟨t,U⟩ : Occ V E)) from hm),obligation,bonusFor]
    rw [ite_eq_left (show low g P F (⟨t,U⟩ : Occ V E).1 J from hl)]
    exact le_trans (B.adjustment J).2.1 (le_add_of_nonneg_left hu)
  have ho := position_exclusive (mem_filter.mp hu).2 hm
  have hx := B.min_count ht hu ho
  rw [h₂,Nat.cast_ofNat] at hx
  rw [B.charge_site (b:=⟨t,U⟩) (known_two a ht hu ho h₂) ho]
  linarith only [hx, Price.g0]

end Brief
end
end R67.Era.Season.Scene
