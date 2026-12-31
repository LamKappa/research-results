import RP.SF165.Supply.Carrier

/-! At most N waves and the last-intersection accounting. Adapted from v3 Campaign through CombinedPrice. -/

/- Campaign -/
namespace R65.Supply.Net
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net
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

variable {N₀ : ℕ}
namespace Source
variable (a₀ : Source g f A₁ ids y M₀ T₀)


include a₀ in
omit [Fintype V] [Fintype E] in
theorem sum_le (hs : Z ⊆ ids) : ∑ i ∈ Z,y i ≤ T₀ := by
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ hi _ => (a₀.positive _ hi).le)).trans a₀.sum

include a₀ in
omit [Fintype V] [Fintype E] in
theorem T_pos : 0 ≤ T₀ := (sum_nonneg fun _ h => (a₀.positive _ h).le).trans a₀.sum

include a₀ in
omit [Fintype V] [Fintype E] in
theorem sum_arms (hs : Z ⊆ ids) : packSize * ∑ i ∈ Z,y i ≤ T₀ :=
  (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs (fun _ hi _ => (a₀.positive _ hi).le))
    pack_pos.le).trans a₀.scaled

def stops (J₁ Z Z₁ : Finset ι) (H : Finset E) :=
  (∑ i ∈ a₀.active (J₁ ∪ Z₁) H (Z \ Z₁),y i) ≤ prec*T₀

structure Limits (M₀ D₀ γ : ℚ) (N₀ : ℕ) : Prop where
  M : 0 ≤ M₀
  boost : 1 ≤ D₀
  age : 1 ≤ (N₀:ℚ)*prec
  room : 2+8*(N₀:ℚ) ≤ D₀*prec
  gap : 0 < γ
  first : D₀*(factor D₀*M₀)*γ ≤ 1
  extra : factor D₀*M₀*((N₀:ℚ)+1)*(2*γ) ≤ prec

structure Record (J₁ : Finset ι) (root : Finset E) (X₀ : Finset V) (levels : Finset ℚ)
    (b₀ : ι → ℚ) (D₀ R : ℚ) (r₀ : ℕ) (q : Rack V E) (Z₁ : Finset ι) : Prop where
  held : a₀.based (J₁ ∪ Z₁) X₀
  form : g.Woven root X₀ levels q (tips Z₁) (g.endsAt f) (twice y) (twice b₀) D₀ R
    (factor D₀*M₀) prec r₀
  density : g.Density root levels q Z₁ f y b₀ M₀ (factor D₀*M₀) r₀
  paid : g.spill root levels q (a₀.goods (J₁ ∪ Z₁)) D₀ ≤
     (2+8*(r₀:ℚ))*T₀ + D₀*prec*(2*packSize*∑ i ∈ Z₁,y i)
  clock : (r₀:ℚ)*prec*T₀ ≤ ∑ i ∈ Z₁,y i

include a₀ in
theorem first_wave (hb : a₀.based J₁ X₀) (h : g.Guard root X₀ D₀ R)
    (ht : D₀*g.bill (root \ a₀.goods J₁) ≤ 2*T₀)
    (levels : Finset ℚ) (b₀ : ι → ℚ) :
    a₀.Record J₁ root X₀ levels b₀ D₀ R 0 (emptyRack V E) ∅ := by
  refine ⟨by simpa only [union_empty] using hb,?_,g.density_empty _ _ _ _ _ _ _ _,?_,by simp⟩
  · rw [show tips (∅ : Finset ι)=∅ by simp [tips]]
    exact g.fabric_blank h _ _ _ _ _ _
  simp only [union_empty,spill,raw_blank,Nat.cast_zero,mul_zero,add_zero,sum_empty]
  have h0 : g.hooksBill levels (emptyRack V E)=0 := by
    simp [hooksBill,emptyRack,Patch.blank,fare]
  rw [h0,add_zero]
  exact ht

variable {a₀}
theorem Record.last (h : a₀.Record J₁ root X₀ levels b₀ D₀ R r₀ q Z₁)
    (hl : Limits M₀ D₀ γ N₀) (hs : Z₁ ⊆ ids) (hr : r₀ ≤ N₀) :
    g.bill (raw root levels q \ a₀.goods (J₁ ∪ Z₁)) +g.hooksBill levels q ≤ 3*prec*T₀ := by
  have hd := zero_lt_one.trans_le hl.boost
  have hle : (2+8*(r₀:ℚ)) ≤ D₀*prec := le_trans (by gcongr) hl.room
  have hprec : 0 < prec := prec_pos
  refine le_of_mul_le_mul_left (h.paid.trans ?_) hd
  linarith only [mul_le_mul_of_nonneg_right hle a₀.T_pos,
    mul_le_mul_of_nonneg_left (a₀.sum_arms hs) (mul_pos hd hprec).le]

end Source

end
end R65.Supply.Net

/- CampaignStep -/
namespace R65.Supply.Net
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net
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

variable {N₀ : ℕ}
namespace Source
variable (a₀ : Source g f A₁ ids y M₀ T₀)


variable {a₀}

theorem Limits.rate (hl : Limits M₀ D₀ γ N₀) (hr : r₀ < N₀) :
    factor D₀*M₀*((r₀:ℚ)+1)*(2*γ) ≤ prec := by
  have hκ := mul_nonneg (factor_pos hl.boost).le hl.M
  have hγ := hl.gap
  exact le_trans (by gcongr) hl.extra

theorem Record.advance [Nonempty V] (h : a₀.Record J₁ root X₀ levels b₀ D₀ R r₀ q Z₁)
    (hl : Limits M₀ D₀ γ N₀) (hr : r₀ < N₀)
    (hs : SideScale Z y b₀ levels γ) (hz : Z ⊆ ids) (hJ : J₁ ⊆ ids) (hprev : Z₁ ⊆ Z)
    (hgo : ¬ a₀.stops J₁ Z Z₁ (raw root levels q)) :
    ∃ q' Z',Z' ⊆ Z ∧ a₀.Record J₁ root X₀ levels b₀ D₀ R (r₀+1) q' Z' := by
  let H := raw root levels q
  let S := a₀.active (J₁ ∪ Z₁) H (Z \ Z₁)
  let L := g.stageSites root X₀ levels q
  let I := J₁ ∪ (Z₁ ∪ S)
  let κ := factor D₀*M₀
  have hκ := mul_nonneg (factor_pos hl.boost).le hl.M
  have hprec : 0 < prec := prec_pos
  have hS : S ⊆ Z \ Z₁ := filter_subset _ _
  have hnew := hS.trans sdiff_subset
  have hI : I ⊆ ids := union_subset hJ ((union_subset hprev hnew).trans hz)
  have hd : Disjoint Z₁ S := disjoint_sdiff_self_right.mono_right hS
  have hprev' : J₁ ∪ Z₁ ⊆ I :=
    union_subset_union (Subset.refl _) subset_union_left
  have hcur : S ⊆ I := subset_union_right.trans subset_union_right
  have hold := hprev'.trans hI
  have hmove (j) (hj : j ∈ tips S) :
      g.connectedTo (a₀.goods I) L (g.endsAt f j) ∧
      g.nearby L (g.endsAt f j) (M₀*twice y j) :=
    a₀.deployed (H:=H) subset_union_left (sdiff_subset.trans hz) hold h.held subset_union_right hj
      hprev' hcur
  have hsc := hs.subscale hnew
  obtain ⟨w,hfee,hw⟩ := g.wave_reserve R hl.M hl.boost (SideScale.tips hsc) hl.first
    (fun i hi => (hmove i hi).1) (fun i hi => (hmove i hi).2)
  obtain ⟨q',hform,_,hup,hpaid⟩ := h.form.finish (SideScale.tips hsc) hκ hprec.le (tips_sep hd)
    (hl.rate hr) (zero_le_one.trans hl.boost) w hw (Subset.refl L)
  rw [←tips_union] at hform
  have hden := a₀.new_density (J₁ ∪ Z₁) hl.M hκ (hs.subscale (show Z \ Z₁ ⊆ Z from sdiff_subset))
    (hs.subscale hprev) (sdiff_subset.trans hz) disjoint_sdiff_self_right
    (Fabric.fits h.form) h.density hup
  refine ⟨q',Z₁ ∪ S,union_subset hprev hnew,?_,hform,hden,?_,?_⟩
  · exact a₀.based_next (sdiff_subset.trans hz) hold h.held hprev' hcur (by rw [union_assoc])
  · have hmono : J₁ ∪ Z₁ ⊆ I := union_subset_union (Subset.refl _) subset_union_left
    have h0 := (g.spill_good (root:=root) (levels:=levels) (q:=q)
      (a₀.grows hmono) (zero_le_one.trans hl.boost)).trans h.paid
    rw [tips_total] at hfee hpaid
    rw [sum_union hd,Nat.cast_add,Nat.cast_one]
    change g.spill root levels q' (a₀.goods I) D₀ ≤ _
    linarith only [hpaid,h0,hfee,a₀.cost I hI,a₀.sum_arms (hnew.trans hz)]
  · rw [sum_union hd,Nat.cast_add,Nat.cast_one]
    have he : prec*T₀ < ∑ i ∈ S,y i := lt_of_not_ge hgo
    linarith only [he,h.clock]

end Source

end
end R65.Supply.Net

/- CampaignFinish -/
namespace R65.Supply.Net
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net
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

variable {N₀ : ℕ}
namespace Source
variable (a₀ : Source g f A₁ ids y M₀ T₀)


def Done (J₁ Z : Finset ι) (root : Finset E) (X₀ : Finset V) (levels : Finset ℚ)
    (b₀ : ι → ℚ) (D₀ R : ℚ) (N₀ : ℕ) :=
  ∃ r₀ ≤ N₀,∃ q Z₁,Z₁ ⊆ Z ∧ a₀.Record J₁ root X₀ levels b₀ D₀ R r₀ q Z₁ ∧
    a₀.stops J₁ Z Z₁ (raw root levels q)

variable {a₀}

theorem Record.heavy (h : a₀.Record J₁ root X₀ levels b₀ D₀ R r₀ q Z₁)
    (hl : Limits M₀ D₀ γ N₀) (hz : Z ⊆ ids) (hprev : Z₁ ⊆ Z)
    (hgo : ¬ a₀.stops J₁ Z Z₁ (raw root levels q)) : r₀ < N₀ := by
  by_contra! hh
  have he : 1 ≤ (r₀:ℚ)*prec := hl.age.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hh) prec_pos.le)
  have hT := (le_mul_of_one_le_left a₀.T_pos he).trans h.clock
  let S := a₀.active (J₁ ∪ Z₁) (raw root levels q) (Z \ Z₁)
  have hs : S ⊆ Z \ Z₁ := filter_subset _ _
  have h1 := a₀.sum_le (union_subset (hprev.trans hz) ((hs.trans sdiff_subset).trans hz))
  rw [sum_union (disjoint_sdiff_self_right.mono_right hs)] at h1
  have h2 : prec*T₀ < ∑ i ∈ S,y i := lt_of_not_ge hgo
  linarith only [hT,h1,h2,mul_nonneg (show 0 ≤ prec from prec_pos.le) a₀.T_pos]

theorem Record.until_stop [Nonempty V]
    (hl : Limits M₀ D₀ γ N₀) (hs : SideScale Z y b₀ levels γ) (hz : Z ⊆ ids)
    (hJ : J₁ ⊆ ids) (m : ℕ)
    (h : a₀.Record J₁ root X₀ levels b₀ D₀ R r₀ q Z₁)
    (hprev : Z₁ ⊆ Z) (hr : m+r₀=N₀) :
    a₀.Done J₁ Z root X₀ levels b₀ D₀ R N₀ := by
  induction m generalizing r₀ q Z₁ with
  | zero =>
    exact ⟨r₀,by omega,q,Z₁,hprev,h,by
      by_contra hh;have := h.heavy hl hz hprev hh;omega⟩
  | succ m ih =>
    by_cases he : a₀.stops J₁ Z Z₁ (raw root levels q)
    · exact ⟨r₀,by omega,q,Z₁,hprev,h,he⟩
    obtain ⟨q',S',h',hh⟩ := h.advance hl (by omega) hs hz hJ hprev he
    exact ih hh h' (by omega)

theorem launch [Nonempty V] (a₀ : Source g f A₁ ids y M₀ T₀)
    (hl : Limits M₀ D₀ γ N₀) (hs : SideScale Z y b₀ levels γ) (hz : Z ⊆ ids)
    (hJ : J₁ ⊆ ids) (hb : a₀.based J₁ X₀) (h : g.Guard root X₀ D₀ R)
    (ht : D₀*g.bill (root \ a₀.goods J₁) ≤ 2*T₀) :
    a₀.Done J₁ Z root X₀ levels b₀ D₀ R N₀ :=
  (a₀.first_wave hb h ht levels b₀).until_stop hl hs hz hJ N₀ (empty_subset _) (by omega)

end Source

end
end R65.Supply.Net

/- LastDebit -/
namespace R65.Supply.Net
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net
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

variable {N₀ : ℕ}
namespace Source
variable (a₀ : Source g f A₁ ids y M₀ T₀)


omit [Fintype V] [Fintype E] in
theorem unbought (hz₀ : Z ⊆ ids) (h : a₀.stops J₁ Z Z₁ H)
    (hfree : ∑ i ∈ ids \ (J₁ ∪ Z),y i ≤ 2*prec*T₀) :
    ∑ i ∈ ids \ (J₁ ∪ Z₁),observed (a₀.mass (J₁ ∪ Z₁)) H i ≤ 4*prec*T₀ := by
  let I := ids \ (J₁ ∪ Z₁)
  let L := ids \ (J₁ ∪ Z)
  let C := a₀.active (J₁ ∪ Z₁) H (Z \ Z₁)
  have hm (i) (hi : i ∈ I) :
      observed (a₀.mass (J₁ ∪ Z₁)) H i ≤ (if i ∈ L then y i else 0) +
        (if i ∈ C then y i else prec*y i) := by
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    have hy := (a₀.positive _ hi).le
    have h1 : 0 ≤ prec*y i := mul_nonneg prec_pos.le hy
    have h2 := a₀.allowance (J₁ ∪ Z₁) i hi H
    by_cases hL : i ∈ L
    · rw [ite_eq_left hL]
      exact h2.trans (le_add_of_nonneg_right (by split <;> assumption))
    rw [ite_eq_right hL,zero_add]
    split
    · exact h2
    next hc =>
      have hz : i ∈ Z := by
        by_contra h
        exact hL (mem_sdiff.mpr ⟨hi,fun h' =>
          (mem_union.mp h').elim (fun hh => hn (mem_union_left _ hh)) h⟩)
      exact le_of_not_ge fun h => hc (mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨hz,fun hx => hn (mem_union_right _ hx)⟩,h⟩)
  have hf : (∑ i ∈ I.filter (· ∈ L),y i) ≤ 2*prec*T₀ :=
    (sum_le_sum_of_subset_of_nonneg (show I.filter (· ∈ L) ⊆ L from fun _ h => (mem_filter.mp h).2)
      (fun _ hi _ => (a₀.positive _ (mem_sdiff.mp hi).1).le)).trans hfree
  have hL : (∑ i ∈ I.filter (· ∈ C),y i) ≤ prec*T₀ := by
    have hm : ∀ i ∈ C,0 ≤ y i := by
      intro i hi
      have hi' := (mem_sdiff.mp (mem_filter.mp hi).1).1
      exact (a₀.positive _ (hz₀ hi')).le
    exact (sum_le_sum_of_subset_of_nonneg (show I.filter (· ∈ C) ⊆ C from fun _ h =>
      (mem_filter.mp h).2) (fun _ hi _ => hm _ hi)).trans h
  have hpass : ∑ i ∈ I.filter (· ∉ C),prec*y i ≤ prec*T₀ := by
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (a₀.sum_le ((filter_subset _ _).trans sdiff_subset)) prec_pos.le
  have hu := sum_le_sum hm
  rw [sum_add_distrib,←sum_filter,sum_ite] at hu
  linarith only [hu,hf,hL,hpass]

end Source

end
end R65.Supply.Net

/- CombinedPrice -/
namespace R65.Supply.Net
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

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

variable {N₀ : ℕ}
namespace Source
variable (a₀ : Source g f A₁ ids y M₀ T₀)


def netDebit (u : ι → ℚ) (T₀ : ℚ) (root : Finset E) (levels : Finset ℚ)
    (q : Rack V E) (Z₁ : Finset ι) (g : Net V E D) :=
  Cfg.phys*(g.bill (raw root levels q)+g.hooksBill levels q)-(∑ i ∈ Z₁,u i) + 42*prec*T₀

def Earns (u : ι → ℚ) (v : Finset ι → ℚ) :=
  ∀ I ⊆ ids,∀ H,
    Cfg.phys*g.bill (a₀.goods I ∩ H) - (∑ i ∈ I,u i) + 49*prec*T₀ -
        (∑ i ∈ ids \ I,observed (a₀.mass I) H i) ≤ v I

variable {a₀} {u₀ : ι → ℚ} {v : Finset ι → ℚ}

theorem Record.score (h : a₀.Record J₁ root X₀ levels b₀ D₀ R r₀ q Z₁)
    (hl : Limits M₀ D₀ γ N₀) (hr : r₀ ≤ N₀)
    (hs : Z₁ ⊆ Z) (hz : Z ⊆ ids) (hj : J₁ ⊆ ids) (hd : Disjoint J₁ Z)
    (hall : a₀.stops J₁ Z Z₁ (raw root levels q))
    (hfree : ∑ i ∈ ids \ (J₁ ∪ Z),y i ≤ 2*prec*T₀) (he : a₀.Earns u₀ v) :
    netDebit u₀ T₀ root levels q Z₁ g ≤ v (J₁ ∪ Z₁) + ∑ i ∈ J₁,u₀ i := by
  have hx := h.last hl (hs.trans hz) hr
  have hh := a₀.unbought hz hall hfree
  let H := raw root levels q
  let G := a₀.goods (J₁ ∪ Z₁)
  have ha := he _ (union_subset hj (hs.trans hz)) H
  have h1 : g.bill (H \ G)+g.bill (G ∩ H)=g.bill H := by
    rw [inter_comm,←g.disjoint_bill (disjoint_sdiff_inter H G),sdiff_union_inter]
  rw [sum_union (hd.mono_right hs)] at ha
  change g.bill (H \ G) + g.hooksBill levels q ≤ _ at hx
  change Cfg.phys*g.bill (G ∩ H)-_+_-_ ≤ _ at ha
  unfold netDebit
  change Cfg.phys*(g.bill H+g.hooksBill levels q)-_+_ ≤ _
  have hp : Cfg.phys ≤ 1 := by norm_num [Cfg.phys]
  have hn : 0 ≤ 3*prec*T₀ := mul_nonneg (mul_nonneg (by norm_num) prec_pos.le) a₀.T_pos
  linarith only [ha,hh,(mul_le_mul_of_nonneg_left hx phys_pos.le).trans (mul_le_of_le_one_left hn hp),
    congrArg (fun t => Cfg.phys*t) h1]

structure Drawing (g : Net V E D) (f : ι → Pouch D) (y b₀ : ι → ℚ)
    (Z₁ : Finset ι) (A : Finset D) (levels : Finset ℚ)
    (M₀ D₀ R : ℚ) (N₀ : ℕ) (root : Finset E) (q : Rack V E) : Prop where
  request : g.onNames A root
  built : ∃ n ≤ N₀, g.Woven root (g.important A) levels q (tips Z₁)
    (g.endsAt f) (twice y) (twice b₀) D₀ R (factor D₀*M₀) prec n ∧
     g.Density root levels q Z₁ f y b₀ M₀ (factor D₀*M₀) n

theorem real_offer [Nonempty V] (a₀ : Source g f A₁ ids y M₀ T₀)
    (hl : Limits M₀ D₀ γ N₀)
    (hs : SideScale Z y b₀ levels γ) (hz : Z ⊆ ids) (hj : J₁ ⊆ ids) (hd : Disjoint J₁ Z)
    (hR : 0 < R) (hbudget : (2*D₀*R)*(g.important (A₁ ∪ Pouch.collected f J₁)).card ≤ T₀)
    (hfree : ∑ i ∈ ids \ (J₁ ∪ Z),y i ≤ 2*prec*T₀) (he : a₀.Earns u₀ v) :
    ∃ Z₁ ⊆ Z,∃ root q, Drawing g f y b₀ Z₁ (A₁ ∪ Pouch.collected f J₁) levels M₀ D₀ R N₀ root q ∧
       netDebit u₀ T₀ root levels q Z₁ g ≤ v (J₁ ∪ Z₁) + ∑ i ∈ J₁,u₀ i := by
  obtain ⟨root,h₀,h₁,_⟩ := g.raw_core (a₀.on _ hj) hl.boost hR
  have h2 : D₀*R<2*D₀*R := by linarith only [mul_pos (zero_lt_one.trans_le hl.boost) hR]
  have hb : D₀*g.bill (root \ a₀.goods J₁) ≤ 2*T₀ :=
    h₁.trans (by linarith only [hbudget,a₀.cost _ hj])
  obtain ⟨i,hi,q,L,hs',h,hstop⟩ := a₀.launch hl hs hz hj (a₀.initial J₁) (h₀.shield h2) hb
  exact ⟨L,hs',_,_,⟨h₀.on,i,hi,h.form,h.density⟩,h.score hl hi hs' hz hj hd hstop hfree he⟩

end Source

end
end R65.Supply.Net
