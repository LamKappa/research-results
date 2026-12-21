import Word3.Collision
import Word3.RankRawResult
import Word3.RankBinBounds

namespace Word3.Rank.Deploy
open Word3.Ram Carry Collision

def header (k : ℕ) := 64+k
def reps (k : ℕ) := 128+k
def output (k n : ℕ) := reps k+3*n
def matrix (k n : ℕ) (x : Instance) := output k n+4*Raw.total x
def scratch (k n : ℕ) (x : Instance) (size : ℕ) := matrix k n x+size

def Primaries {l : ℕ} (m : Store) (cnt base : ℕ) (v : Fin l → ℤ) : Prop :=
  m cnt = ↑(primaries v).length ∧
    ∀ i : Fin (primaries v).length, m (base+i.val) = ↑((primaries v).get i).val

structure Input (m : Store) (x : Instance) (n k h l t ell size : ℕ) {d : ℕ} (q : Pattern d) :
    Prop where
  left : Primaries m (header k) (reps k) x.A
  right : Primaries m (header k+1) (reps k+n) x.B
  target : Primaries m (header k+2) (reps k+2*n) x.C
  bits : m (header k+3) = ↑(Raw.bits q)
  high : m (header k+4) = h
  middle : m (header k+5) = l
  tail : m (header k+6) = t
  levels : m (header k+7) = ell
  matrixBase : m (header k+13) = matrix k n x
  matrixWords : m (header k+14) = size

structure Kept (m u : Store) (k n : ℕ) (x : Instance) (size : ℕ) : Prop where
  first : ∀ i, header k ≤ i → i < header k+8 → u i = m i
  matrixDescriptor : ∀ i, header k+13 ≤ i → i < header k+15 → u i = m i
  representatives : ∀ i, reps k ≤ i → i < output k n → u i = m i
  matrixData : ∀ i, matrix k n x ≤ i → i < scratch k n x size → u i = m i

def primaryIndex {l : ℕ} (v : Fin l → ℤ) (a : ℤ) :=
  ((Grouped.representative v a).map Fin.val).getD 0

theorem primary_index {l : ℕ} (v : Fin l → ℤ) (i : Fin l) (hi : i ∈ primaries v) :
    primaryIndex v (v i) = i.val := by
  have h : Grouped.representative v (v i) = some i :=
    beq_iff_eq.mp (List.mem_filter.mp hi).2
  simp [primaryIndex,h]

theorem primaries_keys {l : ℕ} (v : Fin l → ℤ) : (unique v).toFinset = Grouped.keys v := by
  ext a
  simp [Collision.unique_mem]

theorem primaries_length {l : ℕ} (v : Fin l → ℤ) : (primaries v).length ≤ l :=
  (List.length_filter_le _ _).trans (by simp)

theorem primaries_data {l cnt base : ℕ} {m : Store} {v : Fin l → ℤ} (h : Primaries m cnt base v) :
    Partition.data m base (unique v) (primaryIndex v) := by
  intro i
  have hi : i.val < (primaries v).length := by simpa [unique] using i.isLt
  let j : Fin (primaries v).length := ⟨i.val,hi⟩
  have he : (unique v).get i = v ((primaries v).get j) := by rw [List.get_eq_getElem];simp [unique,j]
  rw [he,primary_index _ _ (List.get_mem _ _)]
  exact h.2 j

end Word3.Rank.Deploy
