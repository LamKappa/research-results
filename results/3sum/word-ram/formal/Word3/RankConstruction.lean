import Word3.RankExtension
import Word3.RankSelect

/-! Bounded, deterministic row menu for every prime p, ambient dimension d,
and independence test size K. For d=0 or K=0 use a positive extension degree
as well. The search fallback is proved unreachable. -/
namespace Word3.Rank

def fieldSizeTarget (p d K : ℕ) := max 2 (p^(2*K)*d)

def extensionDegree (p d K : ℕ) := Nat.clog p (fieldSizeTarget p d K)

theorem target_gt_one (p d K : ℕ) : 1 < fieldSizeTarget p d K :=
  lt_of_lt_of_le (by decide : 1 < 2) (le_max_left _ _)

variable (p d K : ℕ) [hp : Fact p.Prime]

theorem degree_pos : 0 < extensionDegree p d K :=
  Nat.clog_pos hp.out.one_lt (target_gt_one p d K)

theorem degree_lower : p^(2*K)*d ≤ p^(extensionDegree p d K) :=
  le_trans (le_max_right _ _) (Nat.le_pow_clog hp.out.one_lt _)

theorem degree_upper : p^(extensionDegree p d K) ≤ p * fieldSizeTarget p d K := by
  have h := Nat.pow_pred_clog_lt_self hp.out.one_lt (target_gt_one p d K)
  have h' := Nat.mul_le_mul_left p h.le
  rw [← pow_succ'] at h'
  change p ^ (extensionDegree p d K).pred.succ ≤ p * fieldSizeTarget p d K at h'
  rw [Nat.succ_pred_eq_of_pos (degree_pos p d K)] at h'
  exact h'

abbrev Index (p d K : ℕ) := Dig p (extensionDegree p d K) × Dig p (extensionDegree p d K)

def order (p d K : ℕ) : List (Index p d K) :=
  (allWords p (extensionDegree p d K)) ×ˢ (allWords p (extensionDegree p d K))

theorem order_complete (uv : Index p d K) : uv ∈ order p d K := by
  exact List.mem_product.mpr ⟨mem_allWords _,mem_allWords _⟩

theorem order_length (p d K : ℕ) :
    (order p d K).length = (p^(extensionDegree p d K))^2 := by
  rw [order,List.length_product,allWords_length,sq]

theorem order_bound :
    (order p d K).length ≤ (p*fieldSizeTarget p d K)^2 := by
  rw [order_length]
  exact Nat.pow_le_pow_left (degree_upper p d K) _

theorem order_nodup : (order p d K).Nodup := by
  have he : (order p d K).toFinset = Finset.univ := by
    ext i
    simp [order_complete p d K]
  have hc : (order p d K).toFinset.card = (order p d K).length := by
    rw [he,Finset.card_univ,Fintype.card_prod,Fintype.card_fun,ZMod.card,Fintype.card_fin,
      order_length,sq]
  exact Multiset.toFinset_card_eq_card_iff_nodup (m := (order p d K : Multiset (Index p d K))) |>.mp hc

def selectedModulus : Dig p (extensionDegree p d K) :=
  (modulusSearch p (extensionDegree p d K)).getD 0

theorem selectedModulus_valid :
    Irreducible (modulus (selectedModulus p d K)) := by
  obtain ⟨b,hb,hi⟩ := modulusSearch_correct p (degree_pos p d K)
  simpa [selectedModulus,hb] using hi

def menu : Index p d K → Row p d :=
  wordRows (degree_pos p d K) (selectedModulus p d K)

theorem menu_balanced : Balanced (menu p d K) K :=
  wordRows_balanced _ _ (selectedModulus_valid p d K) (degree_lower p d K)

end Word3.Rank
