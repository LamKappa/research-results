import RP.SF167.BandHistory
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}
namespace Band
variable {j : V → ℕ} {D₀ k m n : ℕ}


omit [DecidableEq V] in
theorem shift_average (p : V → ℚ) (S : Finset V) (j : V → ℕ) :
    ∃ m < shifts, (1-Δ)*value p S ≤ value p (keep S j m) := by
  let g' (m : ℕ) := value p (S.filter fun v => j v % shifts = m)
  have hs : ∑ m ∈ range shifts, g' m = value p S :=
    sum_fiberwise_of_maps_to (fun v _ => mem_range.mpr (Nat.mod_lt (j v) shifts_pos)) p
  obtain ⟨m,hm,hmin⟩ := exists_min_image (range shifts) g' (nonempty_range_iff.mpr shifts_pos.ne')
  have hle := sum_le_sum hmin
  rw [hs,sum_const,nsmul_eq_mul,card_range] at hle
  have he : g' m + value p (keep S j m) = value p S :=
    sum_filter_add_sum_filter_not S (fun v => j v % shifts = m) p
  refine ⟨m,mem_range.mp hm,?_⟩
  have hcast : (shifts:ℚ)=100000000 := by norm_num [shifts]
  rw [hcast] at hle
  unfold Δ
  linarith only [hle,he]

variable [Fintype V]

theorem comparison (h : Checked g N p k L) (hb : B ⊆ L)
    (ht : g.joins F S) (hs : B ⊆ S) (hx : x ∈ S) (hf : F ⊆ N) :
    (1-3*Δ)*value p B ≤ g.bill F + peak p L := by
  obtain ⟨n,_,d,_,hd⟩ := h
  have he : g.rooted N x (insert x B) (g.bill F) :=
    ⟨F,hf,le_rfl,fun _ hy => ht _ hx _ (insert_subset hx hs hy)⟩
  have h1 := hd _ _ _ _ hb he
  unfold reduced at h1
  linarith only [h1,d.floor _ _ (g.walk_self N x)]

theorem Covered.all (hp : ∀ v, 0 ≤ p v) (h : Covered g N p k) : g.Settled N p := by
  intro F hf S ht
  rcases S.eq_empty_or_nonempty with he|hne
  · rw [he,sum_empty,mul_zero]
    exact add_nonneg (g.bill_nn _) (peak_nn _ _)
  obtain ⟨x,hx,hmax⟩ := peak_owner hp hne
  obtain ⟨j,_,_,hh⟩ := h x
  let A := Split.live S p
  have ha : A ⊆ S := Split.live_sub _ _
  have hu : A ⊆ under p x := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2,(le_peak _ (ha hv)).trans_eq hmax.symm⟩
  obtain ⟨m,hm,havg⟩ := shift_average p A j
  have hk : keep A j m ⊆ keep (under p x) j m := filter_subset_filter _ hu
  have h1 := comparison (hh m hm) hk ht ((filter_subset _ _).trans ha) hx hf
  have hcap : peak p (keep (under p x) j m) ≤ peak p S := by
    apply peak_le (peak_nn _ _)
    intro v hv
    exact (mem_filter.mp (mem_filter.mp hv).1).2.2.trans_eq hmax
  have he : (∑ v ∈ S, p v) = value p A := Split.sum_surviving (fun v _ => hp v)
  rw [he]
  unfold Δ at h1 havg ⊢
  linarith only [h1,hcap,havg,value_nn hp A]

/-- Unrooted statement (7)–(8). A no-bid answer is backed by the
whole family of bounded-width tables, even for an unbounded comparator. -/
theorem band_separation (g : Net V E D) (N : Finset E) (hp : ∀ v, 0 ≤ p v)
    (h0 : Enough shifts k) :
    (∃ C S, g.Gain N p C S) ∨ (Covered g N p k ∧ g.Settled N p) :=
  (check_prices g N hp h0).imp_right (fun h => ⟨h,h.all hp⟩)

end Band
end
end R67.Net
