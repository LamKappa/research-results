import Word3.RankCellLoop
import Word3.RankDeploy
import Word3.Numbering

/-! Signed indicator-weight readouts with one row per representative target
and high labels in the Numbering.labels order. The term table may be
consumed frame by frame in this order. -/

namespace Word3.Rank.CellRam
open Finset Word3.Ram DotRam Packed Terms
variable {A : Type} {p d h l k n : ℕ} [hp : Fact p.Prime]

def row (D : Data A p d) (P : Plan p d h l) (z : Frame d (k+k)) (c : A) (e : Dig p h) :
    Record p k := ⟨project z (D.z c),D.pairHistogram P k c e z⟩

def chunk (D : Data A p d) (P : Plan p d h l) (z : Frame d (k+k)) (targets : List A) :=
  targets.flatMap fun c => (Numbering.order (Numbering.labels p h)).map (row D P z c)

def records (D : Data A p d) (P : Plan p d h l) (k : ℕ) (targets : List A) :=
  (frames d (k+k)).flatMap fun z => chunk D P z targets

theorem length_chunk (D : Data A p d) (P : Plan p d h l) (z : Frame d (k+k)) (targets : List A) :
    (chunk D P z targets).length = targets.length * p^h := by
  simp [chunk,List.length_flatMap,Numbering.order_size,List.sum_replicate]

theorem length_records (D : Data A p d) (P : Plan p d h l) (k : ℕ) (targets : List A) :
    (records D P k targets).length = d.choose (k+k)*(targets.length*p^h) := by
  simp [records,List.length_flatMap,length_chunk,List.sum_replicate,frames_length]

omit hp in
private theorem flat {X Y : Type} (l : List X) (f : X → List Y) (g : Y → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l <;> simp_all

theorem labels_sum (f : Dig p h → ℕ) :
    ((Numbering.order (Numbering.labels p h)).map f).sum = ∑ e, f e := by
  have he := Numbering.complete (Numbering.labels p h)
  rw [← List.sum_toFinset _ he.uniq]
  congr 1
  ext i
  simp [he.mem i]

theorem result_eq_cert [DecidableEq A] (D : Data A p d) (P : Plan p d h l)
    (targets : List A) (hall : targets.toFinset = D.target) (hu : targets.Nodup)
    (hk : 0 < k) : result (records D P k targets) = D.cert P k := by
  rw [← D.assemble_eq_cert P hk, result, records, flat, frames_sum]
  unfold Data.assemble
  simp_rw [chunk,flat, List.map_map, ← List.sum_toFinset _ hu,hall]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  exact labels_sum _

theorem counts_le (D : Data A p d) (hn : D.Sizes n) (P : Plan p d h l)
    (z : Frame d (k+k)) (c : A) (e : Dig p h) (t : PairType p k) :
    (row D P z c e).counts t ≤ n^2 := by
  unfold row Data.pairHistogram Data.selectedCell fiber Data.records kept
  apply (card_filter_le _ _).trans
  apply (card_filter_le _ _).trans
  apply (card_filter_le _ _).trans
  rw [card_product,sq]
  exact Nat.mul_le_mul hn.left hn.right

theorem counts_valid (D : Data A p d) (hn : D.Sizes n) (P : Plan p d h l)
    (targets : List A) (k : ℕ) : valid (n^2+1) (records D P k targets) := by
  intro a ha t
  obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp ha
  obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp hz
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hc
  exact (counts_le D hn P z c e t).trans (Nat.le_succ _)

end Word3.Rank.CellRam
