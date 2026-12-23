module

public import OFT.Rising

/-! Sharp constants for a unit prefix and arbitrary final endpoint. -/
@[expose] public section

noncomputable section
namespace OFT
open scoped ENNReal
universe u

def ladder (n : ℕ) (a d : ℝ) : Gaps := List.replicate (n+1) a ++ [d]
def equalPrefix (m : ℕ) (a H : ℝ) : Gaps :=
  List.replicate (m-1) a ++ [H-((m-1:ℕ):ℝ)*a]

variable {n m : ℕ} {a d H ε : ℝ} {slot : Bool}

theorem ladder_eq (n : ℕ) (a d : ℝ) : ladder n a d = a::(List.replicate n a ++ [d]) := by
  rw [ladder,List.replicate_succ,List.cons_append]

theorem ladder_pos (n : ℕ) (ha : 0 < a) (hd : 0 < d) : Positive (ladder n a d) := by
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact rep_pos _ ha _ h
  · rwa [List.mem_singleton.mp h]

theorem ladder_sum (n : ℕ) (a d : ℝ) : (ladder n a d).sum = (n+1:ℝ)*a+d := by
  simp [ladder,List.sum_replicate,nsmul_eq_mul]

theorem ladder_len (n : ℕ) (a d : ℝ) : (ladder n a d).length = n+2 := by
  simp [ladder]

theorem rep_gap (n : ℕ) (ha : 0 < a) : MaxGap (List.replicate (n+1) a) = a := by
  rw [List.replicate_succ]
  exact max_eq_left (maxGap_le ha.le (fun x hx => (List.mem_replicate.mp hx).2.le))

theorem ladder_rising (n : ℕ) (had : a ≤ d) : Rising (ladder n a d) := by
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),List.pairwise_singleton ..,?_⟩
  intro x hx y hy
  rwa [(List.mem_replicate.mp hx).2,List.mem_singleton.mp hy]

theorem ladder_strong (n : ℕ) (ha : 0 < a) (had : a ≤ d) :
    (n+2:ℝ) ≤ strength (ladder n a d) := by
  have hh : 0 < MaxGap (List.replicate (n+1) a) := by rwa [rep_gap n ha]
  have he := (term_of_last (g:=ladder n a d) rfl hh).le
  rw [lastRatio,rep_gap n ha,min_eq_right had,List.sum_replicate,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at he
  exact (show (n+2:ℝ) = ((n+1:ℝ)*a+a)/a by field_simp;ring).le.trans he

theorem ladder_exact (n : ℕ) (ha : 0 < a) (hd : 0 < d)
    (hi : slot = true → Integral (ladder n a d)) (early : Bool) :
    Exact.{u} (fixed slot early (ladder n a d)) (min (n+2:ℝ) ((ladder n a d).sum/a)) := by
  have hp := ladder_pos n ha hd
  rcases le_total d a with h|h
  · have h1 : (ladder n a d).sum/a ≤ (n+2:ℝ) := by
      rw [ladder_sum,div_le_iff₀ ha];linarith
    have he : MaxGap (ladder n a d) ≤ a := by
      rw [ladder,maxGap_last _ hd,rep_gap n ha,max_eq_left h]
    rw [min_eq_right h1,ladder_eq]
    rw [ladder_eq] at hp he hi
    exact T5_small hp hi he early
  · have h1 : (n+2:ℝ) ≤ (ladder n a d).sum/a := by rw [ladder_sum,le_div_iff₀ ha];linarith
    rw [min_eq_left h1]
    have hn : ladder n a d ≠ [] := by rw [ladder_eq];simp
    apply exact_of
    · exact (ENNReal.ofReal_le_ofReal (ladder_strong n ha h)).trans (fixed_lower hp hn hi early)
    · simpa using fixed_rising (ladder_len n a d).le (ladder_rising n h) slot early

theorem T5_equal (hm : 2 ≤ m) (ha : 0 < a) (hH : ((m:ℝ)-1)*a < H)
    (hi : slot = true → Integral (equalPrefix m a H)) (early : Bool) :
    Exact.{u} (fixed slot early (equalPrefix m a H)) (min (m:ℝ) (H/a)) := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
  let d := H-(n+1:ℝ)*a
  have he : equalPrefix (n+2) a H = ladder n a d := by simp [equalPrefix,ladder,d]
  have hd : 0 < d := by unfold d;push_cast at hH;linarith
  have hs : (ladder n a d).sum = H := by rw [ladder_sum];unfold d;ring
  rw [he] at hi ⊢
  simpa only [hs,Nat.cast_add,Nat.cast_ofNat] using ladder_exact.{u} n ha hd hi early

theorem T5_disjoint (hm : 2 ≤ m) (ha : 0 < a) (hH : (m:ℝ)*a ≤ H)
    (hε : 0 < ε) (early : Bool) :
    Exact.{u} (scaledGame (equalPrefix m a H) ε early) (m:ℝ) := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
  let d := H-(n+1:ℝ)*a
  have he : equalPrefix (n+2) a H = ladder n a d := by simp [equalPrefix,ladder,d]
  have hd : a ≤ d := by unfold d;push_cast at hH;linarith
  rw [he]
  apply exact_of
  · have hn : ladder n a d ≠ [] := by rw [ladder_eq];simp
    have hl := T3_disjoint.{u} (ladder_pos n ha (ha.trans_le hd)) hn hε early
    push_cast
    exact (ENNReal.ofReal_le_ofReal (ladder_strong n ha hd)).trans hl
  · exact scaled_rising (ladder_len n a d).le (ladder_rising n hd) early

theorem T5_pair (ha : 0 < a) (hH : a < H) (hi : slot = true → Integral [a,H-a]) (early : Bool) :
    Exact.{u} (fixed slot early [a,H-a]) (min 2 (H/a)) := by
  have he : equalPrefix 2 a H = [a,H-a] := by norm_num [equalPrefix]
  rw [←he] at hi ⊢
  simpa using T5_equal.{u} (by decide : 2 ≤ 2) ha (by push_cast;linarith) hi early

end OFT
