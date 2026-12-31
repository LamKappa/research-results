import RP.SF165.Stop.WinnerTime

/-! The degree ledger needed in all three comparisons. The same final
leaf times are used in the true-price recut. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split R67.Net
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B X Y : Finset V} {x y z r v : V} {e i j : I}
    {p q d : V → ℚ} {w c : I → ℚ} {b t u : ℚ}

namespace Scan
variable {a : Scan V I} {n m : ℕ}

variable {f : Preference V}

def support (a : Scan V I) := live a.names a.p
def tails (a : Scan V I) (j : V) := (a.support.erase a.root).erase j
def endLeaves (a : Scan V I) (f : Preference V) (j : V) (n : ℕ) :=
  leaves (a.shape n) (((a.occupied f n).erase a.root).erase j)

omit [DecidableEq V] [DecidableEq I] in
theorem active_sub (a : Scan V I) (n : ℕ) : a.active n ⊆ a.support := by
  intro v hv
  obtain ⟨hh,ht⟩ := live_iff.mp hv
  exact mem_filter.mpr ⟨hh,(a.mesh.nonnegative n).trans_lt ht⟩

theorem local_sub (a : Scan V I) (f : Preference V) (n : ℕ) :
    a.occupied f n ⊆ a.support :=
  (f.sub ..).trans (a.active_sub n)

theorem credit_total (hf : f.ordered a.p a.names) :
    (∑ v ∈ a.support, a.credit f v) =
    a.mesh.area (fun n => ((a.occupied f n).card:ℚ)) := by
  rw [Mesh.area_count a.support _ (fun n _ => a.local_sub f n)]
  exact sum_congr rfl fun _ _ => (credit_exact hf _).symm

theorem end_sub (a : Scan V I) (f : Preference V) (j : V) (n : ℕ) :
    a.endLeaves f j n ⊆ a.tails j := by
  intro x hx
  obtain ⟨hx',_⟩ := mem_filter.mp hx
  obtain ⟨h1,h2⟩ := mem_erase.mp hx'
  obtain ⟨h3,h4⟩ := mem_erase.mp h2
  exact mem_erase.mpr ⟨h1,mem_erase.mpr ⟨h3,a.local_sub f n h4⟩⟩

theorem end_len (a : Scan V I) (f : Preference V) (j : V) :
    a.mesh.area (fun n => ((a.endLeaves f j n).card : ℚ)) ≤
      ∑ v ∈ a.tails j, a.lastLeaf f v := by
  rw [Mesh.area_count (a.tails j) _ (fun n _ => a.end_sub f j n)]
  apply sum_le_sum
  intro v _
  refine le_trans ?_ (a.mesh.duration_le (a.leaf f v))
  apply Mesh.duration_mono
  intro n _ hn
  obtain ⟨h1,h2⟩ := mem_filter.mp hn
  exact ⟨(mem_erase.mp (mem_erase.mp h1).2).2,h2⟩

theorem single_degree (h : a.Sound) (hb : f.best a.names a.root) (j : V) (n : ℕ) :
    ((a.ticks n).card:ℚ) + mark (a.mesh.time n < a.p a.root) ≤
    (a.occupied f n).card + ((a.endLeaves f j n).card:ℚ) + (a.vacancy f n).card := by
  by_cases hx : a.mesh.time n < a.p a.root
  · rw [mark_yes hx]
    exact_mod_cast (front h hb (live_iff.mpr ⟨h.head,hx⟩)).bound (a.traces n) j
  have he : a.ticks n = ∅ := eq_empty_of_forall_notMem fun _ hi =>
    hx (live_iff.mp (in_play h ((a.traces n).sub hi))).2
  rw [he,card_empty,Nat.cast_zero,mark_no hx,add_zero]
  positivity

def vacancyTime (a : Scan V I) (f : Preference V) :=
  a.mesh.area fun n => ((a.vacancy f n).card:ℚ)

theorem census (h : a.Sound) (hf : f.ordered a.p a.names) (hb : f.best a.names a.root)
    (j : V) :
    (∑ i ∈ a.edges, a.w i) + a.p a.root ≤
      (∑ v ∈ a.support, a.credit f v) + (∑ v ∈ a.tails j, a.lastLeaf f v) +
        a.vacancyTime f := by
  have hh := Mesh.area_mono (g:=a.mesh) fun n _ => single_degree h hb j n
  rw [Mesh.area_add,Mesh.area_add,Mesh.area_add,← total h,← credit_total hf] at hh
  have he := Mesh.duration_exact (h.base_grid _ h.head) (h.prize _ h.head).1
  unfold Mesh.duration at he
  rw [he] at hh
  exact hh.trans (add_le_add (add_le_add le_rfl (a.end_len f j)) le_rfl)

theorem leaf_tail (a : Scan V I) (f : Preference V) (j : V) :
    (∑ v ∈ a.tails j, a.lastLeaf f v) ≤ ∑ v ∈ a.tails j, a.credit f v :=
  sum_le_sum fun _ _ => a.leaf_le _ _

end Scan

end
end R65.Stop.Cut
