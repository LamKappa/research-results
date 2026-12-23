module

public import OFT.Scales
public import OFT.Scene

/-! Fixed labels for the entire adversarial instance. Each round
uses only its predecessors to determine its starting time. -/
@[expose] public section

noncomputable section
namespace OFT.Pair
open Finset

abbrev Jobs (q M : ℕ) := (Fin q × Role) ⊕ Fin M
variable {q M : ℕ}

def label (M : ℕ) (i : Fin q) : Role ↪ Jobs q M :=
  ⟨fun j => Sum.inl (i,j),fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2⟩

theorem label_id (M : ℕ) (i : Fin q) (j : Role) : label M i j = .inl (i,j) := rfl

structure Layout (q : ℕ) where
  rounds : Fin q → Round

namespace Layout
variable (L : Layout q) (i : Fin q)

def length (i : Fin q) := power i * (L.rounds i).dur
def beginAt (i : Fin q) := prior univ L.length i
def cutoff (i : Fin q) := L.beginAt i + L.length i
def T := ∑ i, L.length i

theorem len_nat (i : Fin q) : NatTime (L.length i) := (power_int _).mul (L.rounds i).nt
theorem len_pos (i : Fin q) : 0 < L.length i := mul_pos (power_pos _) (L.rounds i).duration.1
theorem len_nn (i : Fin q) : 0 ≤ L.length i := (L.len_pos _).le
theorem len_le (i : Fin q) : L.length i ≤ 400*power i := by
  rw [length,mul_comm]
  exact mul_le_mul_of_nonneg_right ((L.rounds i).duration.2.trans (by norm_num)) (power_pos _).le

theorem start_nat (i : Fin q) : NatTime (L.beginAt i) := prior_nat L.len_nat i
theorem cut_nat (i : Fin q) : NatTime (L.cutoff i) := (L.start_nat i).add (L.len_nat i)
theorem start_lt (i : Fin q) : L.beginAt i < L.cutoff i := lt_add_of_pos_right _ (L.len_pos _)
theorem cut_le (i : Fin q) : L.cutoff i ≤ L.T := prior_le L.len_nn (mem_univ i)
theorem ordered {i j : Fin q} (h : i < j) : L.cutoff i ≤ L.beginAt j := prior_order L.len_nn h

theorem total_nat : NatTime L.T := NatTime.sum fun i _ => L.len_nat i
theorem total_le : L.T ≤ 400 * scaleSum q := by
  rw [scaleSum,mul_sum]
  exact sum_le_sum fun j _ => L.len_le j

theorem remaining (i : Fin q) : L.T - L.cutoff i < power i / 4 := by
  let S := univ.filter (fun j => i < j)
  have he : L.T = L.cutoff i + ∑ j ∈ S, L.length j := split_at L.length i
  have h : ∑ j ∈ S, L.length j ≤ 400*∑ j ∈ S, power j := by
    rw [mul_sum];exact sum_le_sum fun j _ => L.len_le j
  have h' := tail_decay S i (fun _ hj => (mem_filter.mp hj).2)
  linarith [power_pos i]

def zoom (i : Fin q) : Zoom := ⟨L.beginAt i,power i,L.start_nat _,power_int _,power_pos _⟩

def job (i : Fin q) (j : Role) : Offer := (L.zoom i).zoom ((L.rounds i).offer j)
def train (M : ℕ) : Stream (Fin M) :=
  ⟨L.T,fun _ => 1,L.total_nat.nn,fun _ => zero_lt_one⟩

def trainTime {M : ℕ} (j : Fin M) := L.T + prior univ (fun _ : Fin M => (1:ℝ)) j

def data (M : ℕ) : Data (Jobs q M) := Sum.elim (fun x => L.job x.1 x.2)
  (fun j => Offer.unit (L.trainTime j) (L.total_nat.add (prior_nat (fun _ => NatTime.one) _)))

@[simp] theorem data_old (M : ℕ) (i : Fin q) (j : Role) :
    L.data M (.inl (i,j)) = L.job i j := rfl
@[simp] theorem data_new_r (j : Fin M) : (L.data M (.inr j)).r = L.trainTime j := rfl
@[simp] theorem data_new_p (j : Fin M) : (L.data M (.inr j)).p = 1 := rfl
@[simp] theorem job_p (i : Fin q) (j : Role) :
    (L.job i j).p = power i * (L.rounds i).amount j := by rw [job,Zoom.zoom_size,Round.offer_p];rfl
@[simp] theorem job_r (i : Fin q) (j : Role) :
    (L.job i j).r = (L.zoom i).time ((L.rounds i).start j) := by
  change (L.zoom i).time ((L.rounds i).offer j).r = _
  rw [Round.offer_r]

theorem job_release (i : Fin q) (j : Role) :
    L.beginAt i ≤ (L.job i j).r ∧ (L.job i j).r < L.cutoff i := by
  rw [job_r]
  have h := (L.rounds i).released j
  exact ⟨by simpa [zoom] using (L.zoom i).mono h.1,(L.zoom i).strict h.2⟩

theorem train_le (j : Fin M) : L.T ≤ L.trainTime j :=
  le_add_of_nonneg_right (prior_nn (fun _ => zero_le_one) _)

theorem train_upper (j : Fin M) : L.trainTime j + 1 ≤ L.T+M := by
  rw [trainTime,add_assoc]
  exact add_le_add le_rfl
    (by simpa using prior_le (fun _ : Fin M => (zero_le_one : (0:ℝ) ≤ 1)) (mem_univ j))

end Layout
end OFT.Pair
