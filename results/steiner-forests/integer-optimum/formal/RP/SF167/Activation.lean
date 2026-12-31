import RP.SF167.SightSum
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable [Fintype E] {ι : Type} {Z Z₁ Z₂ : Finset ι}
   {r s vₜ : ι → V} {y₀ m : ι → ℚ} {D₀ D₁ R δ α β : ℚ} {i₀ j₀ : ι}

variable [DecidableEq ι] {y b₀ : ι → ℚ} {levels seen : Finset ℚ} {γ δ₀ κ ρ : ℚ}
  {root : Finset E} {X₀ : Finset V} {ℓ : ι → ℚ}

variable {q : Rack V E} {z₀ : Patch V E} {L₁ L₂ : Finset ℚ}
   {rise : ℚ → ℚ} {r₀ : ℕ}

variable {ids : Finset ι} {J₁ J₂ : Finset ι} {f : ι → Pouch D}
    {bands black : Finset ℚ} {C₀ T₀ : ℚ} {A₁ : Finset D} {ν : ι → E → ℚ}

variable {g} [DecidableEq D] {x₀ : Net.Source g f A₁ ids y M₀ T₀}


namespace Source
variable (a₀ : Net.Source g f A₁ ids y M₀ T₀)

def active (J : Finset ι) (H : Finset E) (Z : Finset ι) := activeOn (a₀.mass J) H Z y

omit [Fintype V] [Fintype E] in
theorem active_pair (hZ : Z ⊆ ids)
    (hi : i₀ ∈ a₀.active J₂ H Z) : ∃ e ∈ H,0 < a₀.mass J₂ i₀ e := by
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  by_contra! he
  exact (mul_pos prec_pos (a₀.positive _ (hZ hi))).not_ge (hp.trans (sum_nonpos he))

def based (J : Finset ι) (X : Finset V) :=
  ∀ x ∈ g.important (A₁ ∪ Pouch.collected f J),g.connectedTo (a₀.goods J) X x

omit [Fintype V] [Fintype E] in
theorem initial (J : Finset ι) :
    a₀.based J (g.important (A₁ ∪ Pouch.collected f J)) :=
  fun x hx => ⟨x,hx,g.walk_self _ _⟩

omit [Fintype V] [Fintype E] in
theorem reached {j : ι × Arm} (hZ : Z ⊆ ids) (hi : J₂ ⊆ ids)
    (hb : a₀.based J₂ X) (hj : j ∈ tips (a₀.active J₂ H Z))
    (hprev : J₂ ⊆ J₁) (hI : a₀.active J₂ H Z ⊆ J₁) :
    g.connectedTo (a₀.goods J₁) X (g.endsAt f j) := by
  have ht := tip_iff.mp hj
  obtain ⟨e,_,hp⟩ := a₀.active_pair hZ ht
  obtain ⟨v,hv,hw⟩ := a₀.returns J₂ hi _ (hZ (mem_filter.mp ht).1) e hp j.2
  obtain ⟨u,hu,hm⟩ := hb v hv
  exact ⟨u,hu,g.walk_trans (g.lift_walk hw (a₀.grows (insert_subset (hI ht) hprev)))
    (g.lift_walk hm (a₀.grows hprev))⟩

omit [Fintype V] [Fintype E] in
theorem deployed {j : ι × Arm} (hF : g.vertices H ⊆ U) (hZ : Z ⊆ ids)
    (hi : J₂ ⊆ ids) (hb : a₀.based J₂ X) (hx : X ⊆ U)
    (hj : j ∈ tips (a₀.active J₂ H Z))
    (hprev : J₂ ⊆ J₁) (hI : a₀.active J₂ H Z ⊆ J₁) :
    g.connectedTo (a₀.goods J₁) U (g.endsAt f j) ∧
      g.nearby U (g.endsAt f j) (M₀*twice y j) := by
  have ht := tip_iff.mp hj
  obtain ⟨e,he,hp⟩ := a₀.active_pair hZ ht
  obtain ⟨v,hv,hc⟩ := a₀.contact J₂ _ (hZ (mem_filter.mp ht).1) e hp j.2
  obtain ⟨u,hu,hw⟩ := a₀.reached hZ hi hb hj hprev hI
  exact ⟨⟨_,hx hu,hw⟩,⟨_,hF (g.mem_vertices.mpr ⟨e,he,hv⟩),hc⟩⟩

omit [Fintype V] [Fintype E] in
theorem based_next (hZ : Z ⊆ ids) (hi : J₂ ⊆ ids)
    (hb : a₀.based J₂ X) (hprev : J₂ ⊆ J₁) (hI : a₀.active J₂ H Z ⊆ J₁)
    (hall : J₁ ⊆ J₂ ∪ a₀.active J₂ H Z) : a₀.based J₁ X := by
  have keep (x) (hx : x ∈ g.important (A₁ ∪ Pouch.collected f J₂)) :
      g.connectedTo (a₀.goods J₁) X x := by
    obtain ⟨z,hz,hw⟩ := hb x hx
    exact ⟨z,hz,g.lift_walk hw (a₀.grows hprev)⟩
  have both (d : D) (hd : d ∈ A₁ ∪ Pouch.collected f J₁) :
      g.connectedTo (a₀.goods J₁) X (g.ask d).1 ∧ g.connectedTo (a₀.goods J₁) X (g.ask d).2 := by
    by_cases he : d ∈ A₁ ∪ Pouch.collected f J₂
    · exact ⟨keep _ (g.important_ends he).1,keep _ (g.important_ends he).2⟩
    obtain ⟨i,hj,k,rfl⟩ := Pouch.enters.mp
      ((mem_union.mp hd).resolve_left (fun hz => he (mem_union_left _ hz)))
    have ht := (mem_union.mp (hall hj)).resolve_left
      (fun hh => he (mem_union_right _ (Pouch.enters.mpr ⟨i,hh,k,rfl⟩)))
    exact ⟨a₀.reached (j:=(i,k,false)) hZ hi hb (tip_iff.mpr ht) hprev hI,
      a₀.reached (j:=(i,k,true)) hZ hi hb (tip_iff.mpr ht) hprev hI⟩
  intro v hv
  rcases mem_union.mp hv with hh|hh <;> obtain ⟨d,hd,rfl⟩ := mem_image.mp hh
  · exact (both d hd).1
  exact (both d hd).2

omit [Fintype V] [Fintype E] in
theorem priced (J₂ : Finset ι) (h₀ : 0 ≤ M₀) (hZ : Z ⊆ ids) (hs : SideScale Z y b₀ levels γ)
    (ht : 0 ≤ t) (H : Finset E) (U : Finset V) (c : ℚ) :
    prec*g.labelsHere f (a₀.active J₂ H Z) y b₀ t U c ≤
      g.sightBill H U (c+M₀*t) (M₀*t) := by
  let I := g.here f (a₀.active J₂ H Z) b₀ t U c
  have hi (i) (hi : i ∈ I) : i ∈ Z := (mem_filter.mp (mem_filter.mp hi).1).1
  have hcap (i) (h : i ∈ I) : y i ≤ t :=
    (hs.covers _ (hi _ h)).trans (mem_filter.mp h).2.1
  unfold labelsHere
  rw [mul_sum]
  have hle (i) (h : i ∈ I) : prec*y i ≤ ∑ e ∈ H,a₀.mass J₂ i e :=
    (mem_filter.mp (mem_filter.mp h).1).2
  apply (sum_le_sum hle).trans
  rw [sum_comm,sightBill,sum_filter]
  apply sum_le_sum
  intro e _
  split
  next => exact a₀.cap J₂ I (fun i h => hZ (hi _ h)) e t ht hcap
  next hn =>
    apply sum_nonpos
    intro i h
    by_contra! he
    obtain ⟨z,hv⟩ := (mem_filter.mp h).2.2
    obtain ⟨w,hw,hc⟩ := a₀.contact J₂ i (hZ (hi _ h)) e he z
    exact hn ⟨_,hw,hv.reverse (hc.mono (mul_le_mul_of_nonneg_left (hcap _ h) h₀))⟩

end Source

end
end R67.Net
