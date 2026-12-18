import RP.SF85.BandsFor
namespace R85.Parcel
noncomputable section
open Finset
open scoped Classical
variable {V E D I J : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {R L S K A B T : Finset I}
    {x y z v w e f : V} {i : I} {j : J}
    {u tax : I → ℚ} {b c h r s t d : ℚ} {m n k : ℕ}
    {X Y W : Finset V} [Fintype E]
    {q q' : V → V → ℚ} {dev : Device V I J}
open Net.Band

namespace Bucket
open Net
variable {C : Dial} {y₀ : I → ℚ} {b₀ : I → ℚ} {levels : Finset ℚ} {edges : V × V → ℚ}

structure Sketch (g : Net V E D) (a : I → Pouch D) (y₀ u : I → ℚ) (C : Dial)
    (L : Finset I) (q : V → V → ℚ) where
  bands : I → ℚ
  grid : Finset ℚ
  rates : ℚ → V → V → ℚ
  shape : Shape C y₀ L bands grid
  zero : Ruler g (rates 0)
  promotes : ∀ t ∈ grid,Promotes g a (binAt bands L t)
    (rates (before grid t)) (rates t) u (allowanceRate y₀) (C.lamp.radius*t) (space C)
  cheaper : ∀ x y,g.walk univ x y → jointPrice g q (top C y₀ L) x y ≤ rates (peak y₀ L) x y

def origin (g : Net V E D) (a : I → Pouch D) (y₀ u : I → ℚ) (C : Dial) :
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
    (hm : ∀ i ∈ L,∀ x z : Net.Arm,g.within (g.endsAt a (i,x)) (g.endsAt a (i,z)) (C.lamp.M*y₀ i)) :
    g.Tower a y₀ s₀.bands u L s₀.grid C.lamp (frac C) (ratio C) s₀.rates := by
  exact ⟨s₀.shape.scale,hu,hm,(ratio_pos C).le,s₀.shape.upper,s₀.shape.space,
    multiply _ C.reserve,s₀.zero,fun _ ht => ⟨_,enough_space _,_,Subset.refl _,s₀.promotes _ ht⟩⟩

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
end R85.Parcel

