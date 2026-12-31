import RP.SF165.Public.Scene

namespace R65.Public
noncomputable section
open R67 R67.Net Finset QCode Tempo.Sweep
open scoped Classical
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  {g : Net V E D} {P Q I F : Finset E} {h : History E} {s t : ℚ}
  {w : E → ℚ} {x y z : V} {d e f : D} {S U B : Finset V} {i : E}
  {l : List (Line E)} {ρ : D → ℕ} {p : V → ℚ}
variable {T : Finset (Era V E)} {r q : Era V E} {Y : ℚ}
    {Z L K : Finset (TrialID V E)} {a : TrialID V E} {W J : Finset V}

variable [Fintype D]
open Stop

def Top (g : Net V E D) (ρ : D → ℕ) (r : Era V E) (d : D) : Prop :=
  Era.waits g r d ∧ ∀ e, Era.place g r e = Era.place g r d → ρ e ≤ ρ d

def Leads (g : Net V E D) (P F : Finset E) (ρ : D → ℕ)
    (U : Finset V) (r : Era V E) : Prop :=
  ∃ d, g.target P F d = U ∧ Top g ρ r d

omit [Fintype D] in
theorem at_block (hi : Era.Sound g r) (hb : beside g x d) :
    g.overlay.block r.cmp x = Era.place g r d := by
  rcases hb with rfl|rfl
  · rfl
  · exact (g.overlay.block_eq.mpr (hi.2.1 d)).symm

namespace Scene
variable (c : Scene g P F h S p ρ Y T K)
include c

theorem winner (hr : r ∈ T) (hu : U ∈ Era.clusters g r) :
    ∃ d, Era.place g r d = U ∧ Top g ρ r d := by
  obtain ⟨d,hd,rfl⟩ := Era.attached (c.clock.sound _ hr) hu
  let A := univ.filter fun e => Era.place g r e = Era.place g r d
  have hd' : d ∈ A := mem_filter.mpr ⟨mem_univ _,rfl⟩
  obtain ⟨e,he,hm⟩ := exists_max_image A ρ ⟨_,hd'⟩
  have he' := (mem_filter.mp he).2
  exact ⟨e,he',(c.order _ hr).1.2 (hm _ hd') hd,
    fun f hf => hm f (mem_filter.mpr ⟨mem_univ _,hf.trans he'⟩)⟩

theorem only (hr : r ∈ T) (hd : Top g ρ r d) (he : Top g ρ r e)
    (h₁ : Era.place g r d = Era.place g r e) : d = e :=
  (c.order _ hr).1.1 (le_antisymm (he.2 d h₁) (hd.2 e h₁.symm))

theorem firstPlace (hr : r ∈ T) (hq : q ∈ T) (hle : q.finish ≤ r.finish)
    (hd : Top g ρ r d) : Top g ρ q d := by
  obtain ⟨h₁,h₂⟩ := c.clock.nested hq hr hle
  exact ⟨Era.prior_wait h₁ hd.1,fun e he => hd.2 e (Era.nest_places h₂ he)⟩

theorem lower_lead (U : Finset V) : Lower T (Leads g P F ρ U) := by
  rintro r hr q hq hle ⟨d,hd,he⟩
  exact ⟨d,hd,c.firstPlace hr hq hle he⟩

theorem dominant (hr : r ∈ T) (hd : Top g ρ r d) (hx : beside g x d)
    (hy : beside g y e) (hw : g.walk r.old x y) : ρ e ≤ ρ d := by
  by_contra! hn
  have hi := c.clock.sound _ hr
  have he := (c.order _ hr).1.2 hn.le hd.1
  have hhe := hi.2.2 _ (incident hx hd.1) _ (incident hy he) hw
  exact hn.not_ge (hd.2 e ((at_block hi hy).symm.trans
    ((g.overlay.block_eq.mpr hhe).symm.trans (at_block hi hx))))

theorem taking (hr : r ∈ T) (hd : Top g ρ r d) (hx : beside g x d) : x ∈ r.names := by
  rw [(c.order _ hr).2]
  exact elect_iff.mpr ⟨incident hx hd.1,
    fun _ hw => lead_of_name hx (fun _ h => c.dominant hr hd hx h hw)⟩

theorem rank_top (hr : r ∈ T) (hd : Top g ρ r d) (hx : beside g x d)
    (hy : y ∈ g.target P F d) : rank g ρ y ≤ rank g ρ x := by
  apply lead_of_name hx
  intro e he
  exact hd.2 _ (Era.owner_place c.clock hr
    ((component c.served he).symm.trans (g.block_eq.mpr (g.in_block.mp hy))))

theorem both (hr : r ∈ T) (hd : Top g ρ r d) (x : V) :
    ∃ y ∈ (g.target P F d).erase x, y ∈ r.names ∧ beside g y d := by
  have both' (y : V) (hy : beside g y d) (he : y ≠ x) :
      y ∈ (g.target P F d).erase x ∧ y ∈ r.names ∧ beside g y d := by
    have hb := component c.served hy
    exact ⟨mem_erase.mpr ⟨he,hb ▸ g.block_self _ y⟩,c.taking hr hd hy,hy⟩
  by_cases hh : (g.ask d).1 = x
  · refine ⟨_,both' _ (Or.inr rfl) ?_⟩
    intro h
    exact hd.1 ((h.trans hh.symm).symm ▸ g.walk_self r.old (g.ask d).1)
  · exact ⟨_,both' _ (Or.inl rfl) hh⟩

end Scene
end
end R65.Public
