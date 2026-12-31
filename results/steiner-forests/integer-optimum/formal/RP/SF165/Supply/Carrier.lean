import RP.SF165.Supply.Pouches

/-! Small-accuracy physical offers. Adapted from v3 Carrier through Density. -/

namespace R65.Supply
abbrev Net (V E D : Type) := R67.Net V E D
end R65.Supply

/- Carrier -/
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


abbrev Arm := Width × Bool
def headArm : Arm := (center,false)
def tips (Z : Finset ι) := Z ×ˢ (univ : Finset Arm)
def endsAt (f : ι → Pouch D) (j : ι × Arm) :=
  if j.2.2 then (g.ask (f j.1 j.2.1)).2 else (g.ask (f j.1 j.2.1)).1
def twice (y : ι → ℚ) (j : ι × Arm) := y j.1

omit [DecidableEq ι] in
@[simp] theorem tip_iff {z : ι × Arm} : z ∈ tips Z ↔ z.1 ∈ Z := by simp [tips]

@[simp] theorem tips_union (Z Z' : Finset ι) : tips (Z ∪ Z')=tips Z ∪ tips Z' := by ext; simp

omit [DecidableEq ι] in
theorem tips_sub (h : Z₁ ⊆ Z₂) : tips Z₁ ⊆ tips Z₂ := fun _ hi => tip_iff.mpr (h (tip_iff.mp hi))

omit [DecidableEq ι] in
theorem tips_sep (h : Disjoint Z₁ Z₂) : Disjoint (tips Z₁) (tips Z₂) :=
  disjoint_left.mpr fun _ hi hj => disjoint_left.mp h (tip_iff.mp hi) (tip_iff.mp hj)

omit [DecidableEq ι] in
theorem tips_total (Z : Finset ι) (y : ι → ℚ) : (∑ j ∈ tips Z,twice y j)=
    2*packSize*∑ i ∈ Z,y i := by
  have hl : Fintype.card Arm=Grades.width*2 := by rw [Fintype.card_prod,width_size,Fintype.card_bool]
  rw [tips,sum_product,mul_sum]
  apply sum_congr rfl
  intro i _
  change (∑ _ : Arm,y i) = _
  rw [sum_const,card_univ,hl,nsmul_eq_mul]
  unfold packSize
  push_cast
  ring

omit [DecidableEq ι] in
theorem tips_bin (Z : Finset ι) (b₀ : ι → ℚ) (t : ℚ) :
    binAt (twice b₀) (tips Z) t = tips (binAt b₀ Z t) := by
  ext; simp only [tip_iff,bin_iff,twice]

omit [DecidableEq ι] in
theorem SideScale.tips (s : SideScale Z y b₀ levels γ) :
    SideScale (Net.tips Z) (twice y) (twice b₀) levels γ :=
  ⟨s.gap,s.active,s.double,fun _ hi => s.place _ (tip_iff.mp hi),
    fun _ hi => s.positive _ (tip_iff.mp hi),fun _ hi => s.covers _ (tip_iff.mp hi),
    fun _ hi => s.rate _ (tip_iff.mp hi)⟩

def entered (g : Net V E D) (f : ι → Pouch D) (i : ι) (U : Finset V) (t : ℚ) :=
  ∃ z : Arm,g.nearby U (g.endsAt f (i,z)) t

def here (g : Net V E D) (f : ι → Pouch D) (Z : Finset ι) (b₀ : ι → ℚ)
    (t : ℚ) (U : Finset V) (c : ℚ) :=
  Z.filter fun i => b₀ i ≤ t ∧ g.entered f i U c

def visibleSide (g : Net V E D) (U : Finset V) (c : ℚ) (e : E) :=
  ∃ x,g.edgeEnd e x ∧ g.nearby U x c

def sightBill (g : Net V E D) (F : Finset E) (U : Finset V) (c d : ℚ) :=
  ∑ e ∈ F.filter (g.visibleSide U c),min (g.cost e) d

def labelsHere (g : Net V E D) (f : ι → Pouch D) (Z : Finset ι) (y b₀ : ι → ℚ)
    (t : ℚ) (U : Finset V) (c : ℚ) :=
  ∑ i ∈ g.here f Z b₀ t U c,y i

def observed (ν : ι → E → ℚ) (F : Finset E) (i : ι) := ∑ e ∈ F,ν i e
def activeOn (ν : ι → E → ℚ) (F : Finset E) (Z : Finset ι) (y : ι → ℚ) :=
  Z.filter fun i => prec*y i ≤ observed ν F i

structure Source [DecidableEq D] (g : Net V E D) (f : ι → Pouch D) (A₁ : Finset D) (Z : Finset ι)
    (y : ι → ℚ) (M₀ T₀ : ℚ) where
  goods : Finset ι → Finset E
  mass : Finset ι → ι → E → ℚ
  positive : ∀ i ∈ Z,0 < y i
  scaled : packSize * ∑ i ∈ Z,y i ≤ T₀
  grows : ∀ {I I' : Finset ι},I ⊆ I' → goods I ⊆ goods I'
  cost : ∀ I ⊆ Z,g.bill (goods I) ≤ T₀
  on : ∀ I ⊆ Z,g.onNames (A₁ ∪ Pouch.collected f I) (goods I)
  direct : ∀ i ∈ Z,∀ v w : Arm,g.within (g.endsAt f (i,v)) (g.endsAt f (i,w)) (M₀*y i)
  nonneg : ∀ I i e,0 ≤ mass I i e
  allowance : ∀ I,∀ i ∈ Z,∀ F,observed (mass I) F i ≤ y i
  contact : ∀ I,∀ i ∈ Z,∀ e,0 < mass I i e → ∀ z : Arm,
    ∃ v, g.edgeEnd e v ∧ g.within (g.endsAt f (i,z)) v (M₀*y i)
  returns : ∀ I ⊆ Z,∀ i ∈ Z,∀ e,0 < mass I i e → ∀ z : Arm,
    g.connectedTo (goods (insert i I)) (g.important (A₁ ∪ Pouch.collected f I)) (g.endsAt f (i,z))
  cap : ∀ J,∀ I ⊆ Z,∀ e,∀ c,0 ≤ c → (∀ i ∈ I,y i ≤ c) →
     (∑ i ∈ I,mass J i e) ≤ min (g.cost e) (M₀*c)

omit [Fintype V] [Fintype E] in
theorem Source.sum [DecidableEq D] {g : Net V E D} (a : Source g f A₁ Z y M₀ T₀) : ∑ i ∈ Z,y i ≤ T₀ :=
  (le_mul_of_one_le_left (sum_nonneg fun _ h => (a.positive _ h).le) pack_one).trans a.scaled
end
end R65.Supply.Net

/- SightCap -/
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


variable {g}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq ι] in
theorem entered.mono (h : g.entered f i₀ U c) (h₀ : c ≤ d) :
    g.entered f i₀ U d := by
  obtain ⟨z,h⟩ := h
  exact ⟨z,nearby_in h (Subset.refl _) h₀⟩

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem visibleSide.mono (h : g.visibleSide U c e) (h₀ : c ≤ d) : g.visibleSide U d e := by
  obtain ⟨x,hx,h⟩ := h
  exact ⟨_,hx,nearby_in h (Subset.refl _) h₀⟩

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem sight_mono (hs : F ⊆ G) (h₀ : c ≤ d) (h₁ : 0 ≤ t) :
    g.sightBill F U c t ≤ g.sightBill G U d t := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro e he
    exact mem_filter.mpr ⟨hs (mem_filter.mp he).1,(mem_filter.mp he).2.mono h₀⟩
  exact fun _ _ _ => le_min (g.nn _) h₁

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem sight_split (hs : F ⊆ G ∪ H) (h₁ : 0 ≤ t) :
    g.sightBill F U c t ≤ g.sightBill G U c t + g.bill (H.filter (g.visibleSide U c)) := by
  let W := H.filter (g.visibleSide U c)
  let L := G.filter (g.visibleSide U c)
  let v (e : E) := min (g.cost e) t
  have hv (e) : 0 ≤ v e := le_min (g.nn _) h₁
  apply (sight_mono hs le_rfl h₁).trans
  unfold sightBill
  rw [filter_union]
  have h0 : (∑ e ∈ L ∪ W,v e) + (∑ e ∈ L ∩ W,v e) =
      (∑ e ∈ L,v e)+(∑ e ∈ W,v e) := sum_union_inter
  have hx : 0 ≤ ∑ e ∈ L ∩ W,v e := sum_nonneg fun _ _ => hv _
  exact (le_add_of_nonneg_right hx).trans (h0.trans_le
    (add_le_add le_rfl (sum_le_sum fun _ _ => min_le_left ..)))

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem nearby.reverse (h : g.nearby U x c) (hw : g.within x v t) : g.nearby U v (c+t) := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨u,hu,(hw.symm.trans h).mono (add_comm ..).le⟩

omit [DecidableEq ι] in
omit [Fintype V] in
theorem Fits.local_cost {q : Patch V E} (h : g.Fits q (tips Z) (g.endsAt f) (twice y) κ)
    (hb : ∀ i ∈ Z,b₀ i ≤ t)
    (hp : ∀ i ∈ Z,y i ≤ b₀ i) (h₁ : 0 ≤ κ) :
    g.bill (q.body.filter (g.visibleSide U c)) ≤
      2*packSize*κ*g.labelsHere f Z y b₀ t U (c+κ*t) := by
  obtain ⟨W,h₀,hs⟩ := h.charged
  let I := g.here f Z b₀ t U (c+κ*t)
  have hsub : q.body.filter (g.visibleSide U c) ⊆ (tips I).biUnion W := by
    intro e he
    obtain ⟨he,x,hx,hv⟩ := mem_filter.mp he
    obtain ⟨⟨i,j⟩,hij,h'⟩ := mem_biUnion.mp (hs he)
    have hi := tip_iff.mp hij
    have h₁' : y i ≤ t := (hp _ hi).trans (hb _ hi)
    have hw := (h₀ _ hij).2 _ h' _ hx
    have hf := nearby.reverse hv (hw.mono (mul_le_mul_of_nonneg_left h₁' h₁))
    exact mem_biUnion.mpr ⟨(i,j),tip_iff.mpr (mem_filter.mpr ⟨hi,hb _ hi,j,hf⟩),h'⟩
  have h' : tips I ⊆ tips Z := tips_sub (filter_subset _ _)
  refine (g.bill_mono hsub).trans ((g.bill_family _ _).trans
    ((sum_le_sum (s:=tips I) fun i hi => (h₀ _ (h' hi)).1).trans_eq ?_))
  rw [←mul_sum,tips_total]
  change κ*(2*packSize*g.labelsHere f Z y b₀ t U (c+κ*t)) = _
  ring

end
end R65.Supply.Net

/- SightSum -/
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


variable {g}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq ι] in
theorem by_bin_here (Z : Finset ι) (y b₀ : ι → ℚ) (f : ι → Pouch D)
    (g : Net V E D) (U : Finset V) (t c u : ℚ) :
    g.labelsHere f (binAt b₀ Z u) y b₀ t U c =
      ∑ i ∈ binAt b₀ (g.here f Z b₀ t U c) u,y i := by
  unfold labelsHere
  apply sum_congr _ fun _ _ => rfl
  ext i
  simp only [here,mem_filter,bin_iff]
  tauto

omit [Fintype V] [DecidableEq ι] in
theorem low_caps (h₁ : 0 ≤ κ)
    (hs : SideScale Z y b₀ levels γ)
    (h : ∀ t ∈ levels,g.Fits (q t) (binAt (twice b₀) (tips Z) t) (g.endsAt f) (twice y) κ)
    (c t : ℚ) (U : Finset V) :
    let L := levels.filter (· ≤ t)
    g.bill ((L.biUnion fun u => (q u).body).filter (g.visibleSide U c)) ≤
      2*packSize*κ*g.labelsHere f Z y b₀ t U (c+κ*t) := by
  intro L
  let I := g.here f Z b₀ t U (c+κ*t)
  have hsub : (L.biUnion fun u => (q u).body).filter (g.visibleSide U c) ⊆
      L.biUnion fun u => (q u).body.filter (g.visibleSide U c) := by
    intro e he
    obtain ⟨he,hc⟩ := mem_filter.mp he
    obtain ⟨u,hu,h'⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨h',hc⟩⟩
  have ht (u) (hu : u ∈ L) :
      g.bill ((q u).body.filter (g.visibleSide U c)) ≤ 2*packSize*κ*∑ i ∈ binAt b₀ I u,y i := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hu
    have hg := h u h1
    rw [tips_bin] at hg
    have hb : ∀ i ∈ binAt b₀ Z u,b₀ i ≤ t :=
      fun _ h => (bin_iff.mp h).2.le.trans h2
    unfold I
    rw [←by_bin_here]
    exact Fits.local_cost hg hb (fun _ hi => hs.covers _ (bin_iff.mp hi).1) h₁
  have hI : ∀ i ∈ I,b₀ i ∈ L := fun i hi => mem_filter.mpr
    ⟨hs.place _ (mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩
  have he : (∑ u ∈ L,∑ i ∈ binAt b₀ I u,y i) = ∑ i ∈ I,y i :=
    sum_fiberwise_of_maps_to hI y
  refine (g.bill_mono hsub).trans ((g.bill_family _ _).trans ((sum_le_sum ht).trans_eq ?_))
  rw [←mul_sum,he]
  rfl

omit [Fintype V] [DecidableEq ι] in
theorem sight_layer (h₁ : 0 ≤ κ)
    (hs : SideScale Z y b₀ levels γ)
    (h : ∀ t ∈ levels,g.Fits (q t) (binAt (twice b₀) (tips Z) t) (g.endsAt f) (twice y) κ)
    (ht : 0 ≤ d) :
    g.sightBill (raw root levels q) U c d ≤
      g.sightBill (raw root (aboveAt levels t) q) U c d +
        2*packSize*κ*g.labelsHere f Z y b₀ t U (c+κ*t) := by
  refine (sight_split ?_ ht).trans (add_le_add le_rfl (low_caps h₁ hs h c t U))
  intro e he
  rcases mem_raw.mp he with h|⟨u,hu,h⟩
  · exact mem_union_left _ (mem_raw.mpr (.inl h))
  rcases le_or_gt u t with hl|hl
  · exact mem_union_right _ (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,hl⟩,h⟩)
  exact mem_union_left _ (mem_raw.mpr (.inr ⟨u,mem_filter.mpr ⟨hu,hl⟩,h⟩))

end
end R65.Supply.Net

/- Activation -/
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
    exact hn ⟨_,hw,nearby.reverse hv (hc.mono (mul_le_mul_of_nonneg_left (hcap _ h) h₀))⟩

end Source

end
end R65.Supply.Net

/- Density -/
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


def powerLoad (κ : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => powerLoad κ n + (1+2*packSize*κ*powerLoad κ n)/prec

theorem powload_nn (h : 0 ≤ κ) (n : ℕ) : 0 ≤ powerLoad κ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [powerLoad]
    have he : 0 < prec := prec_pos
    have := pack_pos
    positivity

def inflation (κ M₀ : ℚ) (n : ℕ) := (n:ℚ)*(M₀+κ)
theorem inflation_nn (h : 0 ≤ κ) (h₀ : 0 ≤ M₀) (n : ℕ) :
    0 ≤ inflation κ M₀ n := by unfold inflation;positivity

def Density (g : Net V E D) (root : Finset E) (levels : Finset ℚ) (q : Rack V E)
    (Z : Finset ι) (f : ι → Pouch D) (y b₀ : ι → ℚ) (M₀ κ : ℚ) (r₀ : ℕ) :=
  ∀ t ∈ levels,∀ U c,g.labelsHere f Z y b₀ t U c ≤
    powerLoad κ r₀ * g.sightBill (raw root (aboveAt levels t) q) U
      (c+inflation κ M₀ r₀*t) (M₀*t)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq ι] [DecidableEq D] in
theorem density_empty (g : Net V E D) (root : Finset E) (levels : Finset ℚ)
    (q : Rack V E) (f : ι → Pouch D) (y b₀ : ι → ℚ) (M₀ κ : ℚ) :
    g.Density root levels q ∅ f y b₀ M₀ κ 0 :=
  by simp [Density,labelsHere,here,powerLoad]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq D] in
theorem labels_union (hd : Disjoint Z₁ Z₂) :
    g.labelsHere f (Z₁ ∪ Z₂) y b₀ t U c =
      g.labelsHere f Z₁ y b₀ t U c + g.labelsHere f Z₂ y b₀ t U c := by
  simp only [labelsHere,here,filter_union]
  exact sum_union (hd.mono (filter_subset _ _) (filter_subset _ _))

theorem load_step {a b d e z : ℚ} (hn : a ≤ powerLoad κ r₀*z)
    (hm : prec*b ≤ d+2*packSize*κ*e) (hf : d ≤ z) (hp : e ≤ powerLoad κ r₀*z) (hk : 0 ≤ κ) :
    a+b ≤ powerLoad κ (r₀+1)*z := by
  have he : 0 < prec := prec_pos
  rw [powerLoad,add_mul,div_mul_eq_mul_div]
  refine add_le_add hn ((le_div_iff₀' he).mpr ?_)
  linarith only [hm,hf,mul_le_mul_of_nonneg_left hp (mul_nonneg pack_pos.le hk)]

omit [Fintype V] in
theorem Source.new_density {q' : Rack V E}
    (a₀ : Source g f A₁ ids y M₀ T₀) (J : Finset ι)
    (h₀ : 0 ≤ M₀) (h₁ : 0 ≤ κ) (hs : SideScale Z y b₀ levels γ)
    (hs' : SideScale Z₁ y b₀ levels γ) (hz : Z ⊆ ids) (hd : Disjoint Z₁ Z)
    (h : ∀ t ∈ levels,g.Fits (q t) (binAt (twice b₀) (tips Z₁) t) (g.endsAt f) (twice y) κ)
    (hold : g.Density root levels q Z₁ f y b₀ M₀ κ r₀)
    (hup : ∀ B,raw root B q ⊆ raw root B q') :
    g.Density root levels q' (Z₁ ∪ a₀.active J (raw root levels q) Z) f y b₀ M₀ κ (r₀+1) := by
  intro t ht U c
  rw [labels_union (hd.mono_right (show a₀.active J (raw root levels q) Z ⊆ Z from filter_subset _ _))]
  have hp := (hs.active _ ht).le
  have hm := mul_nonneg h₀ hp
  let c' := c+inflation κ M₀ (r₀+1)*t
  let w := g.sightBill (raw root (aboveAt levels t) q') U c' (M₀*t)
  have hcomp (d : ℚ) (h : d ≤ c') :
      g.sightBill (raw root (aboveAt levels t) q) U d (M₀*t) ≤ w :=
    sight_mono (hup _) h hm
  have prior (d : ℚ) (hle : d+inflation κ M₀ r₀*t ≤ c') :
      g.labelsHere f Z₁ y b₀ t U d ≤ powerLoad κ r₀*w :=
    (hold _ ht _ _).trans (mul_le_mul_of_nonneg_left (hcomp _ hle) (powload_nn h₁ _))
  have he : c+M₀*t+κ*t+inflation κ M₀ r₀*t=c' := by unfold c' inflation;push_cast;ring
  have hu := (a₀.priced J h₀ hz hs hp (raw root levels q) U c).trans
    (sight_layer h₁ hs' h hm (t:=t))
  refine load_step (prior c ?_) hu (hcomp _ ?_) (prior _ he.le) h₁
  · linarith only [he,hm,mul_nonneg h₁ hp]
  linarith only [he,mul_nonneg h₁ hp,mul_nonneg (inflation_nn h₁ h₀ r₀) hp]

end
end R65.Supply.Net
