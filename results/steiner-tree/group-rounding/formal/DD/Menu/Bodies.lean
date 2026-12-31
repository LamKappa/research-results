import DD.LLP.Rows
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

namespace DD.Menu
open Finset
variable {V : Type} [DecidableEq V]

/-- Lists can have duplicate positions. The LP uses the distinct groups
and the rule scan is allowed to visit a group more than once. -/
def words (L : List V) : ℕ → List (Finset V)
  | 0 => [∅]
  | n+1 => words L n ++ L.flatMap (fun v => (words L n).map (insert v))

def groups (L : List V) (k : ℕ) := (words L k).filter fun A => decide (A ≠ ∅)

theorem words_mono {L : List V} {T : Finset V} {k : ℕ} (h : T ∈ words L k) :
    T ⊆ L.toFinset ∧ T.card ≤ k := by
  induction k generalizing T with
  | zero =>
    have t : T = ∅ := by simpa [words] using h
    subst T; simp
  | succ k ih =>
    rw [words] at h
    rcases List.mem_append.mp h with e|e
    · exact ⟨(ih e).1,Nat.le_succ_of_le (ih e).2⟩
    obtain ⟨v,m,n⟩ := List.mem_flatMap.mp e
    obtain ⟨S,hs,rfl⟩ := List.mem_map.mp n
    obtain ⟨s,l⟩ := ih hs
    exact ⟨insert_subset_iff.mpr ⟨List.mem_toFinset.mpr m,s⟩,le_trans (card_insert_le _ _)
      (Nat.succ_le_succ l)⟩

theorem words_all {L : List V} {T : Finset V} {k : ℕ}
    (h : T ⊆ L.toFinset) (l : T.card ≤ k) : T ∈ words L k := by
  induction k generalizing T with
  | zero => simp [words,card_eq_zero.mp (Nat.eq_zero_of_le_zero l)]
  | succ k ih =>
    rw [words]
    by_cases s : T.card ≤ k
    · exact List.mem_append_left _ (ih h s)
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < T.card by omega)
    refine List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨v,List.mem_toFinset.mp (h hv),List.mem_map.mpr ⟨T.erase v,?_,insert_erase hv⟩⟩)
    apply ih ((erase_subset v T).trans h)
    rw [card_erase_of_mem hv];omega

theorem word_power {L : List V} {k : ℕ} (h : L.toFinset.card ≤ k) :
    (words L k).toFinset = L.toFinset.powerset := by
  ext A
  rw [List.mem_toFinset,mem_powerset]
  exact ⟨fun a => (words_mono a).1,fun a => words_all a ((card_le_card a).trans h)⟩

theorem groups_iff {L : List V} {k : ℕ} {S : Finset V} : S ∈ groups L k ↔
    S ⊆ L.toFinset ∧ S.Nonempty ∧ S.card ≤ k := by
  rw [groups,List.mem_filter,decide_eq_true_eq,←nonempty_iff_ne_empty]
  exact ⟨fun a => ⟨(words_mono a.1).1, a.2,(words_mono a.1).2⟩,
    fun a => ⟨words_all a.1 a.2.2,a.2.1⟩⟩

theorem complete (L : List V) {k : ℕ} (p : 1 ≤ k) :
    LLP.Complete id L (groups L k) k (fun v => {v}) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · exact fun _ m => (groups_iff.mp (List.mem_toFinset.mp m)).1
  · exact fun _ m => (groups_iff.mp (List.mem_toFinset.mp m)).2.2
  · intro v m
    exact ⟨List.mem_toFinset.mpr (groups_iff.mpr
      ⟨singleton_subset_iff.mpr m,singleton_nonempty _,by simpa using p⟩), rfl⟩
  · exact fun S sub ne le => ⟨S,groups_iff.mpr ⟨sub,ne,le⟩,rfl⟩
  · exact fun _ m => (groups_iff.mp m).2.1

theorem words_length (L : List V) (k : ℕ) : (words L k).length = (L.length+1)^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    have e (T : List V) :
        (T.flatMap fun v => (words L k).map (insert v)).length = T.length * (words L k).length := by
      induction T with
      | nil => simp
      | cons a T p =>
        rw [List.flatMap_cons,List.length_append,List.length_map,p,List.length_cons,Nat.succ_mul]
        omega
    rw [words,List.length_append,e,ih,pow_succ]
    ring
end DD.Menu
