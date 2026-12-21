import Word3.RankBinRun

/-! Ordinal enumeration of the coordinate sets for the bucket score.
Zero contributions need no histogram. -/

namespace Word3.Rank.BinData
open Finset
variable {d k : ℕ}

def digits (hd : 0 < d) (k t : ℕ) (i : Fin k) : Fin d :=
  ⟨t/d^(k-1-i.val)%d,Nat.mod_lt _ hd⟩

theorem digits_cons (hd : 0 < d) (i : Fin d) {j : ℕ} (hj : j < d^k) :
    digits hd (k+1) (i.val*d^k+j) = Fin.cons i (digits hd k j) := by
  funext t
  cases t using Fin.cases with
  | zero =>
    apply Fin.ext
    simp only [digits,Fin.val_zero,Nat.add_sub_cancel,Nat.sub_zero,Fin.cons_zero]
    rw [Nat.mul_comm i.val,Nat.mul_add_div (Nat.pow_pos hd),
      Nat.div_eq_of_lt hj,Nat.add_zero,Nat.mod_eq_of_lt i.isLt]
  | succ t =>
    have he : k+1-1-t.succ.val = k-1-t.val := by simp;omega
    apply Fin.ext
    simp only [digits,Fin.cons_succ,he]
    let L := d^(k-1-t.val)
    have hdiv : L*d ∣ d^k := by
      rw [show L*d = d^(k-1-t.val+1) by rw [pow_succ]]
      exact Nat.pow_dvd_pow _ (by omega)
    change (i.val*d^k+j)/L%d = j/L%d
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,
      ← Nat.mod_mod_of_dvd (i.val*d^k+j) hdiv,Nat.add_comm (i.val*d^k),
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj]

theorem digits_range (hd : 0 < d) (k : ℕ) :
    coordinateTuples d k = (List.range (d^k)).map (digits hd k) := by
  induction k with
  | zero =>
    simp only [coordinateTuples,pow_zero]
    rw [show (Fin.elim0 : Fin 0 → Fin d) = digits hd 0 0 by exact funext fun i => i.elim0]
    rfl
  | succ k ih =>
    rw [coordinateTuples,pow_succ',Packed.pairs_range,← Packed.fin_range_values d,
      List.flatMap_map,List.map_flatMap]
    apply List.flatMap_congr
    intro i _
    rw [ih,List.map_map,List.map_map]
    apply List.map_congr_left
    intro j hj
    exact (digits_cons hd i (List.mem_range.mp hj)).symm

theorem frame_sorted {t : Fin k → Fin d} :
    (∃ z, asFrame t = some z) ↔ StrictMono t := by
  constructor
  · rintro ⟨z,hz⟩
    rw [asFrame_iff.mp hz]
    exact OrderEmbedding.strictMono _
  · intro hs
    have h : (univ.image t).card = k := by
      rw [card_image_of_injective _ hs.injective,card_univ,Fintype.card_fin]
    exact ⟨⟨_,h⟩,asFrame_iff.mpr (orderEmbOfFin_unique h (fun i =>
      mem_image_of_mem t (mem_univ i)) hs)⟩

def atOrdinal (hd : 0 < d) (f : Frame d k → ℕ) (t : ℕ) :=
  ((asFrame (digits hd k t)).map f).getD 0

theorem atOrdinal_none (hd : 0 < d) (f : Frame d k → ℕ) (t : ℕ)
    (ht : ¬StrictMono (digits hd k t)) : atOrdinal hd f t = 0 := by
  cases e : asFrame (digits hd k t) with
  | none => rw [atOrdinal,e];rfl
  | some z => exact (ht (frame_sorted.mp ⟨z,e⟩)).elim

theorem sum_ordinals (hd : 0 < d) (f : Frame d k → ℕ) :
    ∑ t ∈ range (d^k), atOrdinal hd f t = ∑ z, f z := by
  have h (l : List ℕ) : ((l.filterMap (asFrame ∘ digits hd k)).map f).sum =
      (l.map (atOrdinal hd f)).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.filterMap_cons]
      simp only [Function.comp_apply]
      cases he : asFrame (digits hd k i) with
      | none => simpa [show atOrdinal hd f i = 0 by simp [atOrdinal,he]] using ih
      | some z => simpa [show atOrdinal hd f i = f z by simp [atOrdinal,he]] using ih
  rw [← frames_sum f,frames,digits_range hd,List.filterMap_map,h,← List.sum_toFinset _
    List.nodup_range,List.toFinset_range]

theorem digits_init (hd : 0 < d) (t : ℕ) (i : Fin k) :
    digits hd (k+1) t i.castSucc = digits hd k (t/d) i := by
  apply Fin.ext
  have he : k+1-1-i.castSucc.val = k-1-i.val+1 := by simp;omega
  simp only [digits,he,pow_succ' d,Nat.div_div_eq_div_mul]

theorem digits_last (hd : 0 < d) (t : ℕ) :
    (digits hd (k+1) t (Fin.last k)).val = t%d := by
  simp [digits]

end Word3.Rank.BinData
