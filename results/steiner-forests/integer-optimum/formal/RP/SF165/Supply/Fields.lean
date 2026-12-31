import RP.SF165.Supply.Bundle
import RP.SF165.Supply.Pruning
import RP.SF167.RealRoots

/-! Physical station charges and bundle geometry with a half-price physical unit.
The diameter is a length, not an already rescaled charge. -/

/- StrandCharge -/
namespace R65.Supply.Net
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable {g} [Fintype E] {q q' : V → V → ℚ} {st : g.Posts F X}
open R65.Supply.Sale
open R67.Parcel (Supplied)

variable (st : g.Posts F X)

theorem rate_nn (hq : Ruler g q) (e : E) : 0 ≤ st.rateEdge q e :=
  div_nonneg (hq.nn ..) (Nat.cast_nonneg _)

theorem amount_tasks (hq : Ruler g q) (H : Finset E) :
    expense q (st.jobs H) ≤ st.tollOf q H :=
  st.quote_sum H (fun _ => hq.nn ..) (rate_nn st hq) (fun _ hw => (st.segment_toll _ hw).ge)

theorem along_price (hf : g.forest F) (hq : Ruler g q)
    (hx : x ∈ X) (hy : y ∈ X) (hw : g.walk F x y) :
    q x y ≤ st.tollOf q (g.path F x y) :=
  (hq.funded (st.jobs_supply _) (st.travels hf hx hy hw)).2.trans (amount_tasks st hq _)

theorem first_price (hf : g.forest F) (hq : Ruler g q) : st.tollOf q F ≤ Cfg.phys*g.bill F := by
  rw [st.total_toll,R67.Net.bill,←g.strand_sum F X,mul_sum]
  refine sum_le_sum fun W hW => hq.buy ⟨g.strand F X W,?_,le_rfl⟩
  rw [st.line _ hW];exact g.path_walk hf (st.ready W hW)



end
end R65.Supply.Net

/- ActualLinks -/
namespace R65.Supply.Net
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable {g} [Fintype E] {q q' : V → V → ℚ} {st : g.Posts F X}
    {ι : Type} [DecidableEq ι] {Z Z₁ Z₂ : Finset ι} {f : ι → Pouch D} {r : ι → V}
    {vₜ : ι × Arm → V} {i₀ j₀ : ι} {z₀ : ι × Arm} {y₀ b₀ u₀ tax : ι → ℚ}
    {b₁ t₀ D₀ R₀ h₁ h₂ δ₀ : ℚ} {r₀ k n m N₀ : ℕ}
    {pkg : Patch V E}
open R65.Supply.Sale
open R67.Parcel (Supplied)


theorem direct_amount (hs : Supplied g univ W₁) :
    expense (groundPrice g) W₁ = Cfg.phys*g.fare W₁ := by
  rw [expense,fare,mul_sum]
  apply sum_congr rfl
  intro z hz
  simp only [projected,groundPrice,amount,metric,ite_eq_left (hs _ hz)]
  unfold Sale.direct R67.Parcel.direct
  have := R67.p_pos
  field_simp

theorem expense_cap (h : Ruler g q) (hs : Supplied g univ W₁) :
    expense q W₁ ≤ Cfg.phys*g.fare W₁ := by
  rw [←direct_amount hs]
  apply sum_le_sum
  intro z hz
  simp only [projected,groundPrice,ite_eq_left (hs _ hz)]
  exact h.le (hs _ hz)

theorem real_travel (hs : Supplied g univ W₁) (hx : g.pairNet.shortIn W₁ x y c) :
    g.within x y c ∧ g.jobGraph.walk W₁ x y := by
  obtain ⟨K,hk,hw,hc⟩ := hx
  have hK : Supplied g univ K := fun _ h => hs _ (hk h)
  obtain ⟨h1,h2⟩ := (ruler_start g).funded hK hw
  rw [groundPrice,ite_eq_left h1,direct_amount hK] at h2
  obtain ⟨F,hF,hb⟩ := direct_link h1
  exact ⟨⟨_,hF,(le_of_mul_le_mul_left (hb.trans h2) phys_pos).trans hc⟩,
    g.jobGraph.lift_walk hw hk⟩

structure Stops (g : Net V E D) (f : ι → Pouch D) (Z : Finset ι)
    (U X : Finset V) (q : V → V → ℚ) (t c : ℚ) where
  site : ι × Arm → V
  links : V → Finset (V × V)
  high : ∀ j ∈ tips Z, site j ∈ U
  mark : ∀ j ∈ tips Z, site j ∈ X
  close : ∀ j ∈ tips Z, g.within (g.endsAt f j) (site j) t
  route : ∀ j ∈ tips Z,g.jobGraph.walk (links (site j)) (g.endsAt f j) (site j)
  clear : ∀ v,Supplied g univ (links v)
  split : ∀ v w,v≠w → Disjoint (links v) (links w)
  total : (∑ v,expense q (links v)) ≤ c

omit [DecidableEq ι] in
theorem stops_exist (hq : Ruler g q) (hs : Supplied g univ W₁)
    (ht : ∀ j ∈ tips Z,g.pairNet.nearRoot W₁ (U ∩ X) (g.endsAt f j) t)
    (hc : expense q W₁ ≤ c) : Nonempty (g.Stops f Z U X q t c) := by
  obtain ⟨s,A,hA,h⟩ := g.pairNet.real_roots (r:=g.endsAt f) (radius:=fun _ => t) ht
  have hall : ∀ v,Supplied g univ (A v) := fun v _ he => hs _ (hA v he)
  have hp (j) (hj : j ∈ tips Z) := real_travel (hall (s j)) (h.access _ hj)
  refine ⟨s,A,fun _ hj => (mem_inter.mp (h.assign _ hj)).1,
    fun _ hj => (mem_inter.mp (h.assign _ hj)).2,
    fun _ hj => (hp _ hj).1,fun _ hj => (hp _ hj).2,hall,h.disjoint,?_⟩
  have hdis : (↑(univ : Finset V) : Set V).PairwiseDisjoint A := fun _ _ _ _ he => h.disjoint _ _ he
  unfold expense
  rw [←sum_biUnion hdis]
  exact (hq.reduce (biUnion_subset.mpr fun v _ => hA v)).trans hc

end
end R65.Supply.Net

/- ActualStops -/
namespace R65.Supply.Net
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable {g} [Fintype E] {q q' : V → V → ℚ} {st : g.Posts F X}
    {ι : Type} [DecidableEq ι] {Z Z₁ Z₂ : Finset ι} {f : ι → Pouch D} {r : ι → V}
    {vₜ : ι × Arm → V} {i₀ j₀ : ι} {z₀ : ι × Arm} {y₀ b₀ u₀ tax : ι → ℚ}
    {b₁ t₀ D₀ R₀ h₁ h₂ δ₀ : ℚ} {r₀ k n m N₀ : ℕ}
    {pkg : Patch V E}
open R65.Supply.Sale
open R67.Parcel (Supplied)


omit [DecidableEq ι] in
theorem Stops.build (st : g.Posts F X) (hq : Ruler g q) (hf : g.forest F)
    (hfit : g.Fits pkg (tips Z) (g.endsAt f) (twice y₀) b₁)
    (hup : g.linkedUp pkg (tips Z) (g.endsAt f) U t)
    (hb : pkg.body ⊆ F) (hx : pkg.marks ⊆ X) :
    Nonempty (g.Stops f Z U X q t (st.tollOf q pkg.body + Cfg.phys*g.fare pkg.legs)) := by
  let W := st.jobs pkg.body ∪ pkg.legs
  have hs : Supplied g univ W := fun _ h =>
    (mem_union.mp h).elim (st.jobs_supply _ _) (hfit.serves _)
  have ht (j) (hj : j ∈ tips Z) :
      g.pairNet.nearRoot W (U ∩ X) (g.endsAt f j) t := by
    obtain ⟨y,hy,h1,h2⟩ := hup _ (mem_union_right _ (mem_image_of_mem _ hj))
    have hm := hfit.listed (mem_image_of_mem _ hj)
    rw [insert_eq_of_mem hm] at h1 h2
    refine ⟨y,mem_inter.mpr ⟨hy,hx h1⟩,h2 W subset_union_right ?_⟩
    intro x hx' z hz c hc
    exact (st.carries_at hf hb x (hx hx') z (hx hz) c hc).more subset_union_left
  exact stops_exist hq hs ht ((hq.combine _ _).trans
    (add_le_add (amount_tasks st hq _) (expense_cap hq hfit.serves)))

namespace Stops
variable (s : g.Stops f Z U X q t c)

def yards (I : Finset ι) := (tips I).image s.site
def side (v : V) := expense q (s.links v)
def allowance (I : Finset ι) := ∑ v ∈ s.yards I,s.side v

omit [DecidableEq ι] in
theorem stopsAt (h : Z₁ ⊆ Z) (hz : z₀ ∈ tips Z₁) :
    s.site z₀ ∈ U ∧ s.site z₀ ∈ X ∧ s.site z₀ ∈ s.yards Z₁ :=
  ⟨s.high _ (tips_sub h hz),s.mark _ (tips_sub h hz),mem_image_of_mem _ hz⟩

omit [DecidableEq ι] in
theorem via (h : Z₁ ⊆ Z) (hz : z₀ ∈ tips Z₁) :
    g.jobGraph.walk ((s.yards Z₁).biUnion s.links) (g.endsAt f z₀) (s.site z₀) :=
  g.jobGraph.lift_walk (s.route _ (tips_sub h hz))
    (subset_biUnion_of_mem _ (s.stopsAt h hz).2.2)

omit [DecidableEq ι] in
theorem paid (hq : Ruler g q) (I : Finset ι) :
    expense q ((s.yards I).biUnion s.links) ≤ s.allowance I :=
  hq.family _ _

omit [DecidableEq ι] in
theorem total_pay (hq : Ruler g q) (I : Finset ι) :
    s.allowance I ≤ c :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hq.nonnegative _)).trans s.total

theorem add_pay (h : Disjoint (s.yards Z₁) (s.yards Z₂)) :
    s.allowance (Z₁ ∪ Z₂)=s.allowance Z₁+s.allowance Z₂ := by
  unfold allowance
  rw [show s.yards (Z₁ ∪ Z₂) = s.yards Z₁ ∪ s.yards Z₂ by rw [yards,tips_union,image_union];rfl,
    sum_union h]

end Stops

end
end R65.Supply.Net

/- BridgeBand -/
namespace R65.Supply.Net
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable {g} [Fintype E] {q q' : V → V → ℚ} {st : g.Posts F X}
    {ι : Type} [DecidableEq ι] {Z Z₁ Z₂ : Finset ι} {f : ι → Pouch D} {r : ι → V}
    {vₜ : ι × Arm → V} {i₀ j₀ : ι} {z₀ : ι × Arm} {y₀ b₀ u₀ tax : ι → ℚ}
    {b₁ t₀ D₀ R₀ h₁ h₂ δ₀ : ℚ} {r₀ k n m N₀ : ℕ}
    {pkg : Patch V E}
open R65.Supply.Sale
open R67.Parcel (Supplied)

namespace Stops
variable (s : g.Stops f Z U X q t c) (st : g.Posts F X)

omit [DecidableEq ι] in
theorem arm (hf : g.forest F) (hx : x ∈ X) (ha : Z₁ ⊆ Z)
    (hse : ∀ z ∈ s.yards Z₁,g.between F x z y) (hi : z₀ ∈ tips Z₁) :
    g.jobGraph.walk (st.jobs (g.path F x y) ∪ (s.yards Z₁).biUnion s.links)
      x (g.endsAt f z₀) := by
  obtain ⟨_,hm,hs⟩ := s.stopsAt ha hi
  have h1 := st.all_jobs hf hx hm (hse _ hs) (g.path_sub _ _ _)
  exact g.jobGraph.walk_trans (g.jobGraph.lift_walk h1 subset_union_left)
    (g.jobGraph.lift_walk (g.jobGraph.walk_symm (s.via ha hi)) subset_union_right)

omit [DecidableEq ι] in
theorem furnish (hf : g.forest F) (hq : Ruler g q)
    (hx : x ∈ X) (hy : y ∈ X) (hxy : g.walk F x y)
    (ha : Z₁ ⊆ Z) (hsub : Z₁ ⊆ Z₂) (hn : Z₁.Nonempty) (hk : Z₁.card ≤ k)
    (hse : ∀ z ∈ s.yards Z₁,g.between F x z y)
    (hr : central g f b₁ x y Z₁) :
    Bundle g f Z₂ q b₁ k x y Z₁ (st.tollOf q (g.path F x y)+s.allowance Z₁) := by
  let H := st.jobs (g.path F x y) ∪ (s.yards Z₁).biUnion s.links
  refine ⟨hsub,hn,hk,hr,H,?_,?_,?_⟩
  · intro e he
    rcases mem_union.mp he with h|h
    · exact st.jobs_supply _ _ h
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp h
    exact s.clear v _ hv
  · intro z hz
    rcases mem_insert.mp hz with h|h
    · rw [h];exact g.jobGraph.lift_walk (st.travels hf hx hy hxy) subset_union_left
    have hw (i) (hi : i ∈ Z₁) (z : Arm) :=
      s.arm st hf hx ha hse (z₀:=(i,z)) (tip_iff.mpr hi)
    rcases mem_union.mp h with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact hw i.1 (mem_product.mp hi).1 (i.2,false)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact hw i.1 (mem_product.mp hi).1 (i.2,true)
  exact (hq.combine ..).trans (add_le_add (amount_tasks st hq _) (s.paid hq _))

theorem unit_price (hf : g.forest F) (hq : Ruler g q)
    (hx : x ∈ X) (hy : y ∈ X) (hxy : g.walk F x y)
    (ha : Z₁ ⊆ Z) (hsub : Z₁ ⊆ Z₂) (hn : Z₁.Nonempty) (hk : Z₁.card ≤ k)
    (hse : ∀ z ∈ s.yards Z₁,g.between F x z y)
    (hr : central g f b₁ x y Z₁) (u tax : ι → ℚ) :
    PathBill g f Z₂ q u tax b₁ k x y Z₁
      (st.tollOf q (g.path F x y)+s.allowance Z₁+discount u tax Z₁) :=
  .unit (s.furnish st hf hq hx hy hxy ha hsub hn hk hse hr)

end Stops

end
end R65.Supply.Net

/- FirstCell -/
namespace R65.Supply.Net
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable {g} [Fintype E] {q q' : V → V → ℚ} {st : g.Posts F X}
    {ι : Type} [DecidableEq ι] {Z Z₁ Z₂ : Finset ι} {f : ι → Pouch D} {r : ι → V}
    {vₜ : ι × Arm → V} {i₀ j₀ : ι} {z₀ : ι × Arm} {y₀ b₀ u₀ tax : ι → ℚ}
    {b₁ t₀ D₀ R₀ h₁ h₂ δ₀ : ℚ} {r₀ k n m N₀ : ℕ}
    {pkg : Patch V E}
open R65.Supply.Sale
open R67.Parcel (Supplied)

namespace Stops
variable (s : g.Stops f Z U X q t c) (st : g.Posts F X)

def priorTo (g : Net V E D) (F : Finset E) (a x y : V) := g.path F a x ⊆ g.path F a y

/-- A layout ready for erasing one older interval. The forward order is
the inclusion order on prefixes, so zero-length edges require no tie in length. -/
structure InOrder (s : g.Stops f Z U X q t c) (a b : V) (I : Finset ι) (S : Finset ι) (F : Finset E) (k : ℕ) (r : ℚ) : Prop where
  here : I ⊆ Z
  labels : I ⊆ S
  nodes : ∀ z ∈ s.yards I,g.between F a z b
  first : ∀ J ⊆ I,J.Nonempty → ∃ A ⊆ J,A.Nonempty ∧ A.card ≤ k ∧
    (∀ x ∈ s.yards A,∀ y ∈ s.yards A, central g f r x y A) ∧
    (∀ x ∈ s.yards A,∀ y ∈ s.yards (J \ A),x ≠ y ∧ priorTo g F a x y)

omit [DecidableEq ι] in
theorem yards_sub (h : Z₁ ⊆ Z₂) : s.yards Z₁ ⊆ s.yards Z₂ :=
  image_mono _ (tips_sub h)

omit [DecidableEq ι] in
theorem yards_nonempty (h : Z₁.Nonempty) : (s.yards Z₁).Nonempty := by
  obtain ⟨i,hi⟩ := h
  exact ⟨_,mem_image_of_mem s.site (tip_iff.mpr hi : (i,headArm) ∈ tips Z₁)⟩

omit [DecidableEq ι] in
theorem yards_marked (h : Z₁ ⊆ Z) : s.yards Z₁ ⊆ X := by
  intro w hw
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
  exact s.mark j (tips_sub h hj)

omit [DecidableEq ι] in
theorem sites_max (hf : g.forest F) (hw : g.walk F a b)
    (h : ∀ z ∈ s.yards Z₁,g.between F a z b) (hn : Z₁.Nonempty) :
    ∃ x ∈ s.yards Z₁,∃ y ∈ s.yards Z₁,
      priorTo g F a x y ∧ g.walk F x y ∧ ∀ z ∈ s.yards Z₁,g.between F x z y := by
  obtain ⟨x,hx,h₁⟩ := exists_min_image _ (fun v => (g.path F a v).card) (s.yards_nonempty hn)
  obtain ⟨y,hy,h₂⟩ := exists_max_image _ (fun v => (g.path F a v).card) (s.yards_nonempty hn)
  have hx' := g.between_walk (h x hx)
  have hy' := g.between_walk (h y hy)
  exact ⟨x,hx,y,hy,g.path_sort hw (h _ hx) (h _ hy) (h₁ _ hy),
    g.walk_trans (g.walk_symm hx') hy',fun z hz =>
      g.mid_walk hf hx' (g.path_sort hw (h _ hx) (h _ hz) (h₁ _ hz))
        (g.path_sort hw (h _ hz) (h _ hy) (h₂ _ hz)) (g.between_walk (h _ hz)) hy'⟩

omit [Fintype V] [Fintype E] in
theorem split_price (st : g.Posts F X) (hf : g.forest F) (hw : g.walk F a b)
    (hx : g.between F a x b) (hy : g.between F a y b) (hxy : priorTo g F a x y) :
    st.tollOf q (g.path F x y) + st.tollOf q (g.path F y b) = st.tollOf q (g.path F x b) := by
  have hb := g.walk_trans (g.walk_symm (g.between_walk hx)) hw
  have hz := g.mid_walk hf (g.between_walk hx) hxy (g.between_sub hy) (g.between_walk hy) hw
  rw [g.path_delete hf (g.between_walk hz) hb (g.between_sub hz)]
  unfold Posts.tollOf
  rw [add_comm]
  exact sum_sdiff (g.between_sub hz)

end Stops

end
end R65.Supply.Net

/- ChainFill -/
namespace R65.Supply.Net
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable {g} [Fintype E] {q q' : V → V → ℚ} {st : g.Posts F X}
    {ι : Type} [DecidableEq ι] {Z Z₁ Z₂ : Finset ι} {f : ι → Pouch D} {r : ι → V}
    {vₜ : ι × Arm → V} {i₀ j₀ : ι} {z₀ : ι × Arm} {y₀ b₀ u₀ tax : ι → ℚ}
    {b₁ t₀ D₀ R₀ h₁ h₂ δ₀ : ℚ} {r₀ k n m N₀ : ℕ}
    {pkg : Patch V E}
open R65.Supply.Sale
open R67.Parcel (Supplied)

namespace Stops
variable (s : g.Stops f Z U X q t c) (st : g.Posts F X)

theorem fill_from (hf : g.forest F) (hq : Ruler g q) (hw : g.walk F a b) (hb : b ∈ X)
    (h : s.InOrder a b Z₁ Z₂ F k b₁) (I : Finset ι)
    (hi : I ⊆ Z₁) (hx : x ∈ X) (hx' : g.between F a x b)
    (hmin : ∀ z ∈ s.yards I, priorTo g F a x z) (u tax : ι → ℚ) :
    PathBill g f Z₂ q u tax b₁ k x b I
      (st.tollOf q (g.path F x b)+s.allowance I+discount u tax I) := by
  induction I using Finset.strongInductionOn generalizing x with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|hn
    · have hx₀ := g.walk_trans (g.walk_symm (g.between_walk hx')) hw
      have hu : s.allowance ∅=0 := by simp [allowance,yards,tips]
      refine (PathBill.plain (g.lift_walk hx₀ (subset_univ _))).raise ?_
      simpa [hu,discount] using along_price st hf hq hx hb hx₀
    obtain ⟨A,hA,hmain,hk,hr,horder⟩ := h.first I hi hn
    have ha := s.yards_sub (hA.trans hi)
    obtain ⟨v,hv,w,hw',hvw,hv',hs⟩ :=
      s.sites_max hf hw (fun _ he => h.nodes _ (ha he)) hmain
    have hv₀ := h.nodes _ (ha hv)
    have hw₀ := h.nodes _ (ha hw')
    have hsub := (hA.trans hi).trans h.here
    have hm := s.yards_marked hsub
    have p₁ := s.unit_price st hf hq (hm hv) (hm hw') hv' hsub ((hA.trans hi).trans h.labels)
      hmain hk hs (hr _ hv _ hw') u tax
    have p₂ := ih _ (sdiff_ssubset hA hmain) (sdiff_subset.trans hi)
      (hm hw') hw₀ (fun _ he => (horder _ hw' _ he).2)
    have hd : Disjoint A (I \ A) := disjoint_sdiff_self_right
    have hd' : Disjoint (s.yards A) (s.yards (I \ A)) :=
      disjoint_left.mpr fun _ h₁ h₂ => (horder _ h₁ _ h₂).1 rfl
    have ht := s.add_pay hd'
    have hxv := hmin _ (s.yards_sub hA hv)
    have hprice := split_price (q:=q) st hf hw hx' hv₀ hxv
    have hprice' := split_price (q:=q) st hf hw hv₀ hw₀ hvw
    have hzero := g.walk_trans (g.walk_symm (g.between_walk hx')) (g.between_walk hv₀)
    have p₀ := along_price st hf hq hx (hm hv) hzero
    have hr₀ := PathBill.join (.plain (g.lift_walk hzero (subset_univ _)))
      (p₁.join p₂ hd) (disjoint_empty_left _)
    have hc : A ∪ (I \ A)=I := union_sdiff_of_subset hA
    have hdisc : discount u tax I=discount u tax A+discount u tax (I \ A) :=
      (congrArg (discount u tax) hc.symm).trans (sum_union hd)
    rw [empty_union,hc] at hr₀
    rw [hc] at ht
    exact hr₀.raise (by linarith only [hprice,hprice',p₀,ht,hdisc])

theorem fill (hf : g.forest F) (hq : Ruler g q) (hw : g.walk F a b)
    (ha : a ∈ X) (hb : b ∈ X)
    (h : s.InOrder a b Z₁ Z₂ F k b₁) (u tax : ι → ℚ) :
    PathBill g f Z₂ q u tax b₁ k a b Z₁
      (st.tollOf q (g.path F a b)+s.allowance Z₁+discount u tax Z₁) := by
  exact s.fill_from st hf hq hw hb h _ (Subset.refl _) ha (g.between_start ..)
    (fun _ _ => by rw [priorTo,g.path_loop];exact empty_subset _) u tax

end Stops

end
end R65.Supply.Net

/- Parcel -/
namespace R65.Supply.Net
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable {g} [Fintype E] {q q' : V → V → ℚ} {st : g.Posts F X}
    {ι : Type} [DecidableEq ι] {Z Z₁ Z₂ : Finset ι} {f : ι → Pouch D} {r : ι → V}
    {vₜ : ι × Arm → V} {i₀ j₀ : ι} {z₀ : ι × Arm} {y₀ b₀ u₀ tax : ι → ℚ}
    {b₁ t₀ D₀ R₀ h₁ h₂ δ₀ : ℚ} {r₀ k n m N₀ : ℕ}
    {pkg : Patch V E}
open R65.Supply.Sale
open R67.Parcel (Supplied)

namespace Stops
variable (s : g.Stops f Z U X q t c) (st : g.Posts F X)

def cellFor (I : Finset ι) (f : ι → Finset (V × V)) (W : Finset (V × V)) :=
  I.filter fun i => f i=W

structure Ordered (s : g.Stops f Z U X q t c) (F : Finset E) (heads : g.Posts K A)
    (I S : Finset ι) (k : ℕ) (r : ℚ) (group : ι → Finset (V × V)) : Prop where
  existsAt : ∀ i ∈ I,group i ∈ g.labelsOf K A
  ordered : ∀ W ∈ g.labelsOf K A,s.InOrder (heads.head W) (heads.tail W) (cellFor I group W) S F k r
  distinct : ∀ W ∈ g.labelsOf K A,∀ W' ∈ g.labelsOf K A,W≠W' →
    Disjoint (s.yards (cellFor I group W)) (s.yards (cellFor I group W'))

variable {heads : g.Posts K A} {group : ι → Finset (V × V)}
    {s : g.Stops f Z U X q t c}
namespace Ordered
variable (h : s.Ordered F heads Z₁ Z₂ k b₁ group)
include h

theorem along (hf : g.forest F) (hk : K ⊆ F) (hx : heads.ends ⊆ X)
    (hp : Promotes g f Z₂ q q' u₀ tax b₁ k) (hw : W₁ ∈ g.labelsOf K A) :
    q' (heads.head W₁) (heads.tail W₁) ≤
      st.tollOf q (g.strand K A W₁) + s.allowance (cellFor Z₁ group W₁) +
        discount u₀ tax (cellFor Z₁ group W₁) + 4*b₁ := by
  have h₀ := heads.ready W₁ hw
  obtain ⟨h₁,h₂⟩ := heads.start_stop hw
  rw [heads.line _ hw,g.sub_path_eq hf h₀ hk]
  exact hp.lower _ _ _ _ (s.fill st hf hp.prior (g.lift_walk h₀ hk) (hx h₁) (hx h₂)
    (h.ordered _ hw) _ _)

theorem combined (hq : Ruler g q) :
    ∑ W ∈ g.labelsOf K A,s.allowance (cellFor Z₁ group W) ≤ c := by
  have hd : (↑(g.labelsOf K A) : Set (Finset (V × V))).PairwiseDisjoint
      (fun W => s.yards (cellFor Z₁ group W)) :=
    fun _ hw _ hw' he => h.distinct _ hw _ hw' he
  unfold allowance
  rw [←sum_biUnion hd]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => show 0 ≤ s.side _ from hq.nonnegative _)).trans s.total

theorem total (hf : g.forest F) (hk : K ⊆ F) (hx : heads.ends ⊆ X)
    (hp : Promotes g f Z₂ q q' u₀ tax b₁ k) :
    heads.tollOf q' K ≤ st.tollOf q K + c + discount u₀ tax Z₁ +
      (g.labelsOf K A).card*(4*b₁) := by
  rw [heads.total_toll]
  have he : ∑ W ∈ g.labelsOf K A,discount u₀ tax (cellFor Z₁ group W)= discount u₀ tax Z₁ :=
    sum_fiberwise_of_maps_to (s:=Z₁) h.existsAt (fun i => tax i-u₀ i)
  have hs := sum_le_sum fun _ hw => h.along st hf hk hx hp hw
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,he,Posts.tollOf,g.strand_sum] at hs
  exact hs.trans (add_le_add (add_le_add (add_le_add le_rfl (h.combined hp.prior)) le_rfl) le_rfl)

end Ordered

end Stops

end
end R65.Supply.Net
