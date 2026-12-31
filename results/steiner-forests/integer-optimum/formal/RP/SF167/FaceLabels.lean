import RP.SF167.Posts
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


omit [Fintype E] [DecidableEq D] in
theorem face_labels (a : Scene g P F h Y T) :
    Set.InjOn (finalMask g P F T) (faces g P F h T b) := by
  intro J hj K hk he
  have h₁ := last_private (qualified a.clock (at_face.mp hj).2.2).1
  have h₂ := last_private (qualified a.clock (at_face.mp hk).2.2).1
  rw [he,h₂] at h₁
  exact (singleton_inj.mp h₁).symm

omit [Fintype E] [DecidableEq D] in
theorem face_cash (a : Scene g P F h Y T)
    (hs : b ∈ allMixed g P F T) (hw : weight g F b ≤ 3)
    (hj : J ∈ faces g P F h T b) :
    receiver g P F h T a.paths b (finalMask g P F T J) := by
  obtain ⟨ht,hu⟩ := at_book.mp (mem_filter.mp hs).1
  obtain ⟨hJ,h₂,hf⟩ := at_face.mp hj
  obtain ⟨e,he,heJ⟩ := mem_image.mp (owners_seen a (mem_filter.mp hs).1 hJ)
  refine ⟨⟨e,he,?_⟩,J,hf,Or.inl ⟨hs,hw,h₂,rfl⟩⟩
  rw [←true_projection a.clock a.minimal a.routing hs he,heJ]
  exact two_rows a.clock ht hu hJ h₂

omit [Fintype E] [DecidableEq D] in
theorem exact_payees (a : Scene g P F h Y T)
    (hm : mixed g P F (letter g b)) (hs : b ∈ allMixed g P F T)
    (hw : weight g F b ≤ 3) :
    payees g P F h T a.paths b=(faces g P F h T b).image (finalMask g P F T) := by
  ext i
  rw [payees,mem_filter,mem_image]
  constructor
  · rintro ⟨_,⟨e,he,hp⟩,J,hJ,h₁|h₂⟩
    · obtain ⟨_,_,h₂,rfl⟩ := h₁
      obtain ⟨d,hd⟩ := last_named (qualified a.clock hJ).1
      have hx := g.owned a.minimal a.routing (mem_filter.mp he).1
        (show a.paths e d≠0 by rw [hp];exact hd)
      have hn := (last_iff.mp hd).1.symm.trans hx
      have hy := mem_image_of_mem (g.owner P F) he
      rw [crossing_owners a.clock a.minimal hs,←hn] at hy
      exact ⟨J,at_face.mpr ⟨hy,h₂,hJ⟩,rfl⟩
    have hn : owners g P F (word g b.2)={J} := h₂.2.1.symm ▸
      last_private (qualified a.clock hJ).1
    exact (no_mix hn hm).elim
  rintro ⟨J,hj,rfl⟩
  exact ⟨mem_univ _,face_cash a hs hw hj⟩

theorem value_at (hJ : chosenLast g P F h T J) :
    (B.phase J).positive+Price.R*(B.phase J).y ≤ r*B.v (finalMask g P F T J) := by
  rw [phase,ite_eq_left hJ]
  by_cases hi : finalMask g P F T J ∈ B.menu.enabled
  · exact (B.last_price hi).1
  rw [assigned,ite_eq_right hi]
  simpa only [Price.zero,mul_zero,add_zero] using
    mul_nonneg r_pos.le (B.nonneg _ (last_posted a.clock (qualified a.clock hJ).1))

theorem no_overlap (hb : b ∈ book g T) (hm : mixed g P F (letter g b))
    (hJ : J ∈ faces g P F h T b) (hp : (B.kind (letter g b)).preferred=true) :
    (B.phase J).y=0 := by
  rw [B.pref] at hp
  obtain ⟨ht,hu⟩ := at_book.mp hb
  obtain ⟨hJ,h₂,hf⟩ := at_face.mp hJ
  have hd := (qualified a.clock hf).1
  have hi := appears_public a.clock ht hu
  have hj := last_posted a.clock hd
  obtain ⟨d,hw⟩ := last_named hd
  by_contra hy
  have hx := (B.shrink_ok (lt_of_le_of_ne (B.timing J).y (Ne.symm hy))).2
  have hh := Net.exclusive a.history hi hj ((Pricing.preferred a.history hi).mp hp)
    ((Pricing.preferred a.history hj).mp hx) (terminal_present a.clock ht hu hJ h₂ hw) hw
  exact no_mix (hh.symm ▸ last_private hd : owners g P F (word g b.2)={J}) hm

end Brief
end
end R67.Era.Season.Scene
