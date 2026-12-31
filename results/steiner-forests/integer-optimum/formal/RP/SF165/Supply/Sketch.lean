import RP.SF165.Supply.Bands

/-! The public band construction precedes the choice of a last comparison
packet. Every retained set sees one and the same schedule of prices. -/
namespace R65.Supply.Sale
noncomputable section
open Finset
open R67 hiding Menu Net Width Pouch center packSize prec prec_pos
open R65.Supply.Net
open R67.Net hiding Stops Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open scoped Classical
variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D}
    {L S T : Finset I} {i : I} {u y v : I → ℚ} {gauge : Gauge} {t : ℚ}
    {f : I → Pouch D} {q : V → V → ℚ}

def tip (g : Net V E D) (p : Pouch D) (j : Arm) :=
  if j.2 then (g.ask (p j.1)).2 else (g.ask (p j.1)).1

def Near (g : Net V E D) (a : I → Menu D) (L : Finset I) (y : I → ℚ) (M : ℚ) :=
  ∀ i ∈ L,∀ m ∈ (a i).choices,∀ z ∈ (a i).choices,∀ h k : Arm,
    g.within (tip g ((a i).packet m) h) (tip g ((a i).packet z) k) (M*y i)

def Selection (a : I → Menu D) (u : I → ℚ) (f : I → Pouch D) (v : I → ℚ) :=
  ∀ i,∃ m ∈ (a i).choices, f i=(a i).packet m ∧ v i=u i-(a i).fee m

omit [DecidableEq I] in
theorem Selection.base (a : I → Menu D) (u : I → ℚ) :
    Selection a u (fun i => (a i).main) u :=
  fun i => ⟨none,(a i).normal,rfl,(sub_zero _).symm⟩

omit [DecidableEq I] in
theorem Selection.le (h : Selection a u f v) (i : I) : v i ≤ u i := by
  obtain ⟨m,_,_,he⟩ := h i
  exact he.trans_le (sub_le_self _ ((a i).fee_nonneg m))

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem Selection.models (h : Selection a u f v) (ha : Near g a S y gauge.M)
    (hy : ∀ i ∈ S,0 ≤ y i) (h₀ : ∀ i ∈ S,y i ≤ t) :
    Models g a u f v S (gauge.radius*t) := by
  have hr : gauge.M ≤ gauge.radius := by
    unfold Gauge.radius
    linarith only [gauge.lift_pos,mul_pos (Nat.cast_pos.mpr gauge.N_pos) gauge.tick_pos,gauge.dist]
  intro i hi
  obtain ⟨m,hm,hf,he⟩ := h i
  refine ⟨m,hm,hf,he,?_⟩
  intro z hz
  exact (ha i hi m hm z hz headArm headArm).mono
    (mul_le_mul hr (h₀ i hi) (hy i hi) gauge.radius_pos.le)

end
end R65.Supply.Sale

namespace R65.Supply.Net
noncomputable section
open Finset
open R67 hiding Menu Net Width Pouch center packSize prec prec_pos
open R67.Net hiding Stops Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open Sale
open scoped Classical
variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
  [DecidableEq I]

structure Folded (g : Net V E D) (a : I → Menu D) (y₀ u : I → ℚ) (L : Finset I)
    (pr : V × V → ℚ) (lamp : Gauge) (γ : ℚ) : Prop where
  basic : ∀ v : V × V,g.walk univ v.1 v.2 → pr v ≤ Sale.direct g v.1 v.2
  slices : ∀ S ⊆ L,∀ d : ℚ,0 < d → (∀ i ∈ S,y₀ i ≤ d) →
    ∃ Z ⊆ S,(∑ i ∈ S \ Z,y₀ i) ≤ prec*(∑ i ∈ S,y₀ i) ∧
     ∃ b₀ levels β mapQ,
       SideScale Z y₀ b₀ levels γ ∧
       (∀ f v, Selection a u f v → g.Tower f y₀ b₀ v Z levels lamp γ β mapQ) ∧
       peak id levels ≤ d ∧
       g.Published (mapQ (peak id levels)) pr (4*(lamp.radius*peak id levels))

end
end R65.Supply.Net

/- BackedBands -/
namespace R65.Supply.Sale
noncomputable section
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Stops Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open R65.Supply.Net
open R67.Parcel (light_class Spec Device)
open Finset
open scoped Classical
variable {V E D I J : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {R L S K A B T : Finset I}
    {x y z v w e f : V} {i : I} {j : J}
    {u tax : I → ℚ} {b c h r s t d : ℚ} {m n k : ℕ}
    {X Y W : Finset V} [Fintype E]
    {q q' : V → V → ℚ} {dev : Device V I J}
open R67.Net.Band

namespace Bucket
variable {C : Dial} {y₀ : I → ℚ} {b₀ : I → ℚ} {levels : Finset ℚ} {edges : V × V → ℚ}

structure Sketch (g : Net V E D) (a : I → Menu D) (y₀ u : I → ℚ) (C : Dial)
    (L : Finset I) (q : V → V → ℚ) where
  bands : I → ℚ
  grid : Finset ℚ
  rates : ℚ → V → V → ℚ
  shape : Shape C y₀ L bands grid
  zero : Ruler g (rates 0)
  promotes : ∀ t ∈ grid,OffersAll g a (binAt bands L t)
    (rates (before grid t)) (rates t) u (allowanceRate y₀) (C.lamp.radius*t) (space C)
  cheaper : ∀ x y,g.walk univ x y → jointPrice g q (top C y₀ L) x y ≤ rates (peak y₀ L) x y

def origin (g : Net V E D) (a : I → Menu D) (y₀ u : I → ℚ) (C : Dial) :
    Sketch g a y₀ u C ∅ (direct g) where
  bands := fun _ => 0
  grid := ∅
  rates := fun _ => groundPrice g
  shape := initial ..
  zero := ruler_start g
  promotes := by simp
  cheaper := fun x y h => by rw [groundPrice,ite_eq_left h];exact min_le_left ..

namespace Sketch
variable (s₀ : Sketch g a y₀ u C L q)

theorem last : Ruler g (s₀.rates (peak y₀ L)) := by
  rw [←s₀.shape.full]
  have hx : peak id s₀.grid ∈ insert 0 (s₀.grid.image id) := max'_mem _ _
  simp only [image_id,mem_insert] at hx
  rcases hx with hx|hx
  · rw [hx];exact s₀.zero
  exact (s₀.promotes _ hx).next

include s₀ in
theorem extend (h : Stride C y₀ L S) (hne : S.Nonempty)
    (hd : ∀ j ∈ primitive g a y₀ C L S q,¬negative u j) :
    Nonempty (Sketch g a y₀ u C (L ∪ S) ((layer h hne).cost g a q u)) := by
  have hgreen : green g a S q (top C y₀ L) (C.lamp.radius*peak y₀ S) (space C) (lengthBound C) u :=
    fun _ h => le_of_not_gt (hd _ h)
  obtain ⟨q',hp,hq⟩ := (layer h hne).extend s₀.last s₀.cheaper le_rfl hgreen
  let rates (t : ℚ) := if t=peak y₀ S then q' else s₀.rates t
  have ht := h.cap_pos hne
  refine ⟨higherTags s₀.bands y₀ S,_,rates,s₀.shape.extend h hne,?_,?_,?_⟩
  · unfold rates;rw [ite_eq_right ht.ne];exact s₀.zero
  · intro t hh
    rcases mem_insert.mp hh with he|hh
    · subst t
      rw [s₀.shape.added h hne,s₀.shape.before_new h hne]
      unfold rates
      rw [ite_eq_right (h.strict_price hne).ne,ite_eq_left rfl]
      exact hp
    have he : before s₀.grid t ≤ peak y₀ L :=
      peak_le (peak_nn ..) (fun _ hu => s₀.shape.top_le (mem_filter.mp hu).1)
    rw [s₀.shape.binned h hne hh,s₀.shape.before_old h hne hh]
    unfold rates
    rw [ite_eq_right (s₀.shape.top_lt h hne hh).ne,
      ite_eq_right (he.trans_lt (h.strict_price hne)).ne]
    exact s₀.promotes _ hh
  intro v w hw
  rw [h.peak_eq hne,h.top_eq hne];unfold rates; rw [ite_eq_left rfl]
  exact hq v w hw

theorem tower (hu : ∀ i ∈ L,u i ≤ y₀ i)
    (hm : Near g a L y₀ C.lamp.M)
    (f₁ : I → Pouch D) (v₁ : I → ℚ) (hv : Selection a u f₁ v₁) :
    g.Tower f₁ y₀ s₀.bands v₁ L s₀.grid C.lamp (frac C) (ratio C) s₀.rates := by
  refine ⟨s₀.shape.scale,fun i hi => (hv.le i).trans (hu _ hi),?_,(ratio_pos C).le,
    s₀.shape.upper,s₀.shape.space,multiply _ C.reserve,s₀.zero,?_⟩
  · intro i hi x z
    obtain ⟨m,h₀,he,_⟩ := hv i
    unfold R65.Supply.Net.endsAt
    simp only [he]
    exact hm i hi m h₀ m h₀ x z
  intro t ht
  refine ⟨_,enough_space _,_,Subset.refl _,(s₀.promotes _ ht).each f₁ v₁ ?_⟩
  apply hv.models (gauge:=C.lamp) (y:=y₀)
  · exact fun _ hi => hm _ (bin_iff.mp hi).1
  · exact fun _ hi => (s₀.shape.scale.positive _ (bin_iff.mp hi).1).le
  intro i hi
  obtain ⟨hi,he⟩ := bin_iff.mp hi
  exact (s₀.shape.scale.covers _ hi).trans_eq he

theorem listed (h1 : ∀ e : V × V,g.walk univ e.1 e.2 → edges e ≤ direct g e.1 e.2)
    (h2 : ∀ e : V × V,g.walk univ e.1 e.2 → edges e ≤ q e.1 e.2+2*top C y₀ L) :
    g.Published (s₀.rates (peak id s₀.grid)) edges (4*(C.lamp.radius*peak id s₀.grid)) := by
  rw [s₀.shape.full]
  intro e hw
  have hh := s₀.cheaper _ _ hw
  change _ ≤ _ + top C y₀ L
  rw [jointPrice] at hh
  rcases le_total (direct g e.1 e.2) (q e.1 e.2+top C y₀ L) with hx|hx
  · rw [min_eq_left hx] at hh
    exact (h1 _ hw).trans (hh.trans (le_add_of_nonneg_right (top_nn ..)))
  rw [min_eq_right hx] at hh
  linarith only [h2 _ hw,hh]

end Sketch

end Bucket

end
end R65.Supply.Sale

/- ChoiceSize -/
namespace R65.Supply.Sale
noncomputable section
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Stops Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open R65.Supply.Net
open R67.Parcel (light_class Spec Device)
open Finset
open scoped Classical
variable {V E D I J : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {R L S K A B T : Finset I}
    {x y z v w e f : V} {i : I} {j : J}
    {u tax : I → ℚ} {b c h r s t d : ℚ} {m n k : ℕ}
    {X Y W : Finset V} [Fintype E]
    {q q' : V → V → ℚ} {dev : Device V I J}
open R67.Net.Band

namespace Bucket
variable {C : Dial} {y₀ : I → ℚ} {b₀ : I → ℚ} {levels : Finset ℚ} {edges : V × V → ℚ}
def under (y : I → ℚ) (S : Finset I) (j : I → ℕ) (i : I) (l : ℕ) :=
  S.filter fun w => y w ≤ y i ∧ j w % shifts ≠ l

theorem bans (j : I → ℕ) (N : Finset I) (hy : ∀ w ∈ N, 0 ≤ y₀ w) :
    ∃ l < shifts, (∑ w ∈ N with j w % shifts = l, y₀ w) ≤ (∑ w ∈ N, y₀ w)/shifts := by
  let J := fun l => N.filter fun w => j w % shifts = l
  have hd (i) (_ : i < shifts) (l) (_ : l < shifts) (hn : i ≠ l) :
      Disjoint (J i) (J l) :=
    disjoint_left.mpr fun _ hx hy => hn ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  obtain ⟨l,hl,he⟩ := light_class shifts_pos (fun _ _ => filter_subset _ _) hd hy
  exact ⟨l,hl,he⟩

theorem cap_against (j : I → ℕ) (hs : N ⊆ S) (hn : N.Nonempty)
    (hy : ∀ w ∈ N, 0 ≤ y₀ w) :
    ∃ i ∈ N, ∃ l < shifts,
      (∑ w ∈ N \ (under y₀ S j i l ∩ N), y₀ w) ≤ (∑ w ∈ N, y₀ w)/shifts := by
  obtain ⟨i,hi,hmax⟩ := exists_max_image _ y₀ hn
  obtain ⟨l,hl,he⟩ := bans j N hy
  refine ⟨i,hi,l,hl,?_⟩
  have hh : N \ (under y₀ S j i l ∩ N) = N.filter fun w => j w % shifts = l := by
    ext w
    by_cases hw : w ∈ N
    · simp [under,hw,hs hw,hmax _ hw]
    simp [hw]
  rwa [hh]

abbrev key (S : Finset I) := ↥S × Fin shifts

def names (y : I → ℚ) (S : Finset I) (j : I → ℕ) (e : key S) :=
  under y S j e.1.val e.2.val


def printedBank (g : Net V E D) (a : I → Menu D) (y₀ u : I → ℚ) (C : Dial)
    (S : Finset I) (edges : V × V → ℚ) (label : I → ℕ) :=
  ∀ e : key S,∃ q,Nonempty (Sketch g a y₀ u C (names y₀ S label e) q) ∧
     ∀ v : V × V,g.walk univ v.1 v.2 → edges v ≤ q v.1 v.2+2*top C y₀ (names y₀ S label e)

theorem from_print {label : I → ℕ}
    (hp : ∀ i ∈ S,0 < y₀ i) (hu : ∀ i ∈ S,u i ≤ y₀ i)
    (hm : Near g a S y₀ C.lamp.M)
    (hc : ∀ v : V × V,g.walk univ v.1 v.2 → edges v ≤ direct g v.1 v.2)
    (hB : printedBank g a y₀ u C S edges label) :
    g.Folded a y₀ u S edges C.lamp (frac C) := by
  refine ⟨hc,?_⟩
  intro T ht d hd htax
  rcases T.eq_empty_or_nonempty with h|hh
  · subst T
    let k := origin g a y₀ u C
    have h₁ : ∀ i ∈ (∅ : Finset I),u i ≤ y₀ i := by simp
    refine ⟨∅,empty_subset _,by simp,k.bands,k.grid,ratio C,k.rates,k.shape.scale,k.tower h₁ (by simp [Near]),?_,?_⟩
    · rw [k.shape.full,show peak y₀ ∅=0 by simp [peak]];exact hd.le
    exact k.listed hc (fun v hv => (hc _ hv).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (top_nn ..))))
  obtain ⟨i,hi,j,hj,hcost⟩ := cap_against label ht hh (fun _ h => (hp _ (ht h)).le)
  let e : key S := (⟨i,ht hi⟩,⟨j,hj⟩)
  let H := names y₀ S label e
  have hs : H ⊆ S := filter_subset _ _
  obtain ⟨q,⟨k⟩,h₁⟩ := hB e
  have h₀ := k.tower (fun _ h => hu _ (hs h)) (fun _ h => hm _ (hs h))
  refine ⟨H ∩ T,inter_subset_right,?_,k.bands,k.grid,_,k.rates,
    k.shape.scale.subscale inter_subset_left,fun f₁ v₁ hv => (h₀ f₁ v₁ hv).restrict inter_subset_left,?_,k.listed hc h₁⟩
  · apply hcost.trans
    rw [div_le_iff₀' (show (0:ℚ)<shifts from Nat.cast_pos.mpr shifts_pos),
      ←mul_assoc,shifts_Q,one_mul]
  rw [k.shape.full]
  exact peak_le hd.le (fun _ h => (mem_filter.mp h).2.1.trans (htax i hi))

end Bucket

end
end R65.Supply.Sale
