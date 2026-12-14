import OBP.Model

namespace OBP

theorem Pack.combine {n k : ℕ} {s t : Bin} (h : Pack n s) (g : Pack k t) :
    Pack (n+k) (s+t) := by
  induction h with
  | nil => simpa
  | add hf _ ih => simpa [Nat.succ_add, add_assoc] using Pack.add hf ih

theorem Pack.volume {n : ℕ} {s : Bin} (h : Pack n s) : vol s ≤ n := by
  induction h with
  | nil => simp
  | add hf _ ih => rw [vol_add, Nat.cast_add, Nat.cast_one]; linarith [hf.1]

theorem opt_pack {xs : List Item} (hv : Valid xs) : Pack (opt xs) (xs : Bin) := by
  classical
  have h : ∃ n, Pack n (xs : Bin) := by
    induction xs with
    | nil => exact ⟨0, Pack.nil⟩
    | cons x xs ih =>
      obtain ⟨n, hp⟩ := ih hv.1
      have hf : Fits {x} :=
        ⟨by simpa using hv.2.2.2.2, x.a, by simp [Covers, hv.2.2.1]⟩
      exact ⟨_, Pack.add hf hp⟩
  rw [opt, dite_eq_left h]
  exact Nat.find_spec h

theorem opt_le {xs : List Item} {n : ℕ} (h : Pack n (xs : Bin)) : opt xs ≤ n := by
  classical
  rw [opt, dite_eq_left (show ∃ k, Pack k (xs : Bin) from ⟨n,h⟩)]
  exact Nat.find_min' _ h

theorem Online.contents (A : Online) {xs : List Item} (h : Valid xs) :
    (A.run xs).sum = (xs : Bin) := by
  induction xs with
  | nil => simp [A.nil]
  | cons x xs ih =>
    have eq : (A.run (x :: xs)).sum = x ::ₘ (A.run xs).sum := by
      generalize hy : A.run xs = l
      generalize hz : A.run (x :: xs) = r
      have hs := A.step x xs h
      rw [hy, hz] at hs
      cases hs with
      | fresh => simp
      | reuse => simp
    rw [eq, ih h.1]; rfl

theorem Online.good (A : Online) {xs : List Item} (h : Valid xs) :
    ∀ b ∈ A.run xs, b ≠ 0 ∧ Fits b := by
  induction xs with
  | nil => simp [A.nil]
  | cons x xs ih =>
    have prev := ih h.1
    have s := A.step x xs h
    have time : ∀ b ∈ A.run xs, ∀ y ∈ b, y.a ≤ x.a := by
      intro b hb y hy
      apply h.2.1 y
      change y ∈ (xs : Bin)
      rw [← A.contents h.1]
      exact Multiset.mem_of_le (List.single_le_sum (fun _ _ => zero_le) _ hb) hy
    generalize hy : A.run xs = l at s prev time
    generalize hz : A.run (x :: xs) = r at s ⊢
    cases s with
    | fresh =>
      simp only [List.forall_mem_cons]
      exact ⟨⟨by simp, by simpa using h.2.2.2.2, x.a, by simp [Covers, h.2.2.1]⟩, prev⟩
    | reuse p b q hc =>
      simp only [List.forall_mem_append, List.forall_mem_cons] at prev time ⊢
      refine ⟨prev.1, ⟨by simp, ?_, x.a, ?_⟩, prev.2.2⟩
      · rw [vol_cons, add_comm]; exact hc.1
      · intro y hy'
        rcases Multiset.mem_cons.mp hy' with rfl|hy'
        · exact ⟨le_rfl, h.2.2.1⟩
        · exact ⟨time.2.1 y hy', hc.2 y hy'⟩
end OBP
