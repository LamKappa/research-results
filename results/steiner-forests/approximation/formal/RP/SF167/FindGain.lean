import RP.SF167.PrizeList
import RP.SF167.BandGlue
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [QCode V] [QCode E] [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

open ForestDP Anchored
namespace Collection
variable {z : V → V} {c : ℚ}


def tree (F : Finset E) (a : V) (p : V → ℚ) :=
  (findTree g.ends univ.serial F.serial a g.cost p).toFinset

theorem best (hf : g.forest F) (a : V) (hp : ∀ v, 0 ≤ p v) :
    Best g F a p (tree g F a p) := by
  have h := found (g:=g) (vs:=univ.serial) (es:=F.serial) (by simp) (nodup_serial _)
    (by simpa) a hp
  rwa [serial_toFinset] at h

def cap (p : V → ℚ) (a v : V) := if p v ≤ p a then p v else 0

omit [DecidableEq V] [Fintype V] in
omit [QCode V] in
theorem cap_nn (hp : ∀ v, 0 ≤ p v) (a v : V) : 0 ≤ cap p a v := by
  unfold cap; split <;> first | exact hp _ | exact le_rfl

def selected (H : Finset E) (p : V → ℚ) (a : V) :=
  Split.live (g.block H a) (cap p a)

omit [DecidableEq V] in
omit [QCode E] in
omit [QCode V] in
theorem selected_data (hp : ∀ v, 0 ≤ p v) (H : Finset E) (a : V) :
    g.joins H (selected g H p a) ∧ (∀ v ∈ selected g H p a, 0 < p v) ∧
    peak p (selected g H p a) ≤ p a ∧
    ∑ v ∈ selected g H p a, p v = ∑ v ∈ g.block H a, cap p a v := by
  have he (v) (hv : v ∈ selected g H p a) : cap p a v = p v ∧ p v ≤ p a := by
    have h : 0 < cap p a v := (mem_filter.mp hv).2
    unfold cap at h ⊢
    split at h
    next hh => exact ⟨ite_eq_left hh,hh⟩
    exact (lt_irrefl _ h).elim
  refine ⟨fun v hv x hx => g.same_part (g.mem_parts H a) (mem_filter.mp hv).1 (mem_filter.mp hx).1,
    fun v hv => lt_of_lt_of_eq (mem_filter.mp hv).2 (he _ hv).1,
    peak_le (hp _) (fun _ h => (he _ h).2),?_⟩
  exact (sum_congr rfl (fun _ h => (he _ h).1.symm)).trans
    (Split.sum_surviving (fun v (_ : v ∈ g.block H a) => cap_nn hp a v)).symm

omit [DecidableEq V] in
omit [QCode E] in
omit [QCode V] in
theorem wins_against (hp : ∀ v, 0 ≤ p v)
    (ht : T ⊆ F) (hj : g.joins T S) (hx : a ∈ S) (hm : p a = peak p S)
    (h : Best g F a (cap p a) H) :
    g.bill H + peak p (selected g H p a) - ∑ v ∈ selected g H p a, p v ≤
      g.bill T + peak p S - ∑ v ∈ S, p v := by
  have hh := compare g h ht
  have hs : S ⊆ g.block T a := fun v hv => g.in_block.mpr (hj _ hv _ hx)
  have he : ∑ v ∈ S, p v ≤ ∑ v ∈ g.block T a, cap p a v := by
    have hh : ∑ v ∈ S, p v = ∑ v ∈ S, cap p a v :=
      sum_congr rfl fun _ h => (ite_eq_left ((le_peak p h).trans_eq hm.symm)).symm
    exact hh.trans_le (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => cap_nn hp _ _))
  obtain ⟨_,_,h1,h2⟩ := selected_data g hp H a
  unfold netCost at hh
  linarith only [he,hh,hm,h1,h2]

def offered (F : Finset E) (p : V → ℚ) (a : V) :=
  let H := tree g F a (cap p a)
  (H, selected g H p a)

def gains (F : Finset E) (p : V → ℚ) :=
  (univ.image (offered g F p)).filter fun e => g.Gain F p e.1 e.2

theorem few (F : Finset E) (p : V → ℚ) : (gains g F p).card ≤ Fintype.card V :=
  (card_filter_le _ _).trans (card_image_le.trans (card_univ.le))

theorem found_gain (hf : g.forest F) (hp : ∀ v, 0 ≤ p v) :
    (gains g F p).Nonempty ↔ Band.Hit g F p := by
  constructor
  · rintro ⟨⟨T,S⟩,h⟩
    exact ⟨_,_,(mem_filter.mp h).2⟩
  rintro ⟨T,S,ht,hj,hp',hc⟩
  have hn : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hc
    exact (not_lt_of_ge (add_nonneg (g.bill_nn _) (peak_nn _ _))) hc
  obtain ⟨a,ha,he⟩ := peak_owner hp hn
  have h := best g hf a (cap_nn hp a)
  have hh := wins_against g hp ht hj ha he h
  obtain ⟨h1,h2,_⟩ := selected_data g hp (tree g F a (cap p a)) a
  refine ⟨offered g F p a,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),
    h.sub,h1,h2,?_⟩⟩
  dsimp only [offered]
  linarith only [hh,hc]
end Collection
end
end R67.Net
