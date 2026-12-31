import RP.SF165.Ledger.Census
import RP.SF167.RankSupport

namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E}
    {U W J C : Finset V} {i j : Mask D} {d : D}
    {n b : ℕ} 

namespace Sizes
variable {H : Finset (Finset V)} {A : Finset (Era V E)}

variable [tune : Precision] (a : Season.Scene g P F h Y T)
include a

theorem short_list {m : ℕ} (hA : A ⊆ T) (hw : ∀ r ∈ A,count g P F r J ≤ m) :
    (library g P F J A).card ≤ 2*m := by
  rcases A.eq_empty_or_nonempty with ha|ha
  · simp [library,ha]
  obtain ⟨r,hr,he⟩ := exists_min_image _ Era.finish ha
  have hm := hw _ hr
  have hl : (labels g P F J r).card ≤ count g P F r J := card_image_le
  exact (book_size a.clock J hA hr he).trans (by omega)

theorem basic_member (hi : i ∈ a.pureWords J) :
    i ∈ library g P F J (T.filter fun r => count g P F r J ≤ a.cap J) := by
  obtain ⟨_,hh,ho⟩ := mem_filter.mp hi
  have hJ : J ∈ owners g P F i := by rw [ho];exact mem_singleton_self _
  obtain ⟨r,hr,U,hu,hk,hc⟩ := hh.1 _ hJ
  subst i
  refine mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hr,hc⟩,?_⟩
  refine mem_image.mpr ⟨_,mem_filter.mpr ⟨hu,hJ⟩,?_⟩
  funext d
  by_cases he : word g U d = 0
  · simp [key,Net.isolate,he]
  simp [key,Net.isolate,private_name ho he]

theorem basic_bound (J : Finset V) :
    (a.pureWords J).card ≤ 2*a.cap J :=
  (card_le_card (fun _ h => basic_member a (J:=J) h)).trans
    (short_list a (filter_subset ..) fun _ h => (mem_filter.mp h).2)

theorem window (J : Finset V) (m : ℕ) :
    (univ.filter fun i => owners g P F i = {J} ∧
      timely g P F T (fun _ => m) J i).card ≤ 2*m := by
  let B := T.filter fun r => count g P F r J ≤ m
  refine le_trans (card_le_card ?_) (short_list (A:=B) (J:=J) (m:=m) a
    (filter_subset ..) (fun _ h => (mem_filter.mp h).2))
  intro i hi
  obtain ⟨_,ho,r,hr,U,hu,hk,hc⟩ := mem_filter.mp hi
  subst i
  have hJ : J ∈ owners g P F (word g U) := by rw [ho];exact mem_singleton_self _
  refine mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hr,hc⟩,?_⟩
  refine mem_image.mpr ⟨_,mem_filter.mpr ⟨hu,hJ⟩,?_⟩
  funext d
  by_cases he : word g U d = 0
  · simp [key,Net.isolate,he]
  simp [key,Net.isolate,private_name ho he]

end Sizes
end
end R65.Ledger
