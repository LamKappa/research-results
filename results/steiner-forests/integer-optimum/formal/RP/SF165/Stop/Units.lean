import RP.SF165.Core.Params


/-! Multiplicities of a finite multiset of columns. Lists are genuine
lists, so two identical successful bids can have distinct occurrences. -/

namespace R65.Stop
noncomputable section
open Finset
open scoped Classical

namespace Units
def D : ℕ := 100000000
def copies : ℕ := D^2
def quota : ℕ := copies

theorem D_pos : 0 < D := by decide
theorem copies_pos : 0 < copies := pow_pos D_pos _
theorem step : Cfg.h*(D:ℚ) = 1 := by norm_num [D,Cfg.h]
theorem identity : Cfg.h*(copies:ℚ) = D := by
  rw [copies,Nat.cast_pow,sq,← mul_assoc,step,one_mul]

variable {V W : Type} [DecidableEq V] {s : Finset V} {l : List W} {w : W}
    {a : W → Finset V} {p : V → ℚ} {i : V}

def count (a : W → Finset V) (l : List W) (i : V) :=
  (l.filter (fun w => decide (i ∈ a w))).length

def total (f : W → ℚ) (l : List W) := (l.map f).sum

def mass (p : V → ℚ) (s : Finset V) := ∑ v ∈ s, p v

theorem cons (a : W → Finset V) (l : List W) (w : W) (i : V) :
    count a (w::l) i = count a l i + if i ∈ a w then 1 else 0 := by
  by_cases hi : i ∈ a w <;> simp [count,hi]

theorem append (a : W → Finset V) (l k : List W) (i : V) :
    count a (l ++ k) i = count a l i + count a k i := by simp [count]

omit [DecidableEq V] in
theorem charge_cons (f : W → ℚ) (l : List W) (w : W) :
    total f (w::l) = f w + total f l := by simp [total]

omit [DecidableEq V] in
theorem charge_append (f : W → ℚ) (l k : List W) :
    total f (l ++ k) = total f l + total f k := by simp [total]

omit [DecidableEq V] in
theorem charge_sum {I : Type} (S : Finset I) (l : List W) (p : I → W → ℚ) :
    total (fun w => ∑ i ∈ S, p i w) l = ∑ i ∈ S, total (p i) l := by
  induction l with
  | nil => simp [total]
  | cons w l ih => simp only [charge_cons,ih,sum_add_distrib]

omit [DecidableEq V] in
theorem charge_mono {f g : W → ℚ} (h : ∀ w ∈ l, f w ≤ g w) : total f l ≤ total g l := by
  induction l with
  | nil => exact le_rfl
  | cons w l ih =>
    rw [charge_cons,charge_cons]
    exact add_le_add (h _ List.mem_cons_self) (ih fun _ hw => h _ (List.mem_cons_of_mem _ hw))

omit [DecidableEq V] in
theorem charge_nn {f : W → ℚ} (h : ∀ w ∈ l, 0 ≤ f w) : 0 ≤ total f l := by
  induction l with
  | nil => simp [total]
  | cons w l ih =>
    rw [charge_cons]
    exact add_nonneg (h _ List.mem_cons_self) (ih fun _ hw => h _ (List.mem_cons_of_mem _ hw))

theorem charged (hl : ∀ w ∈ l, a w ⊆ s) (p : V → ℚ) :
    total (fun w => mass p (a w)) l = ∑ i ∈ s, (count a l i : ℚ) * p i := by
  induction l with
  | nil => simp [total,count]
  | cons w l ih =>
    rw [charge_cons,ih (fun _ h => hl _ (List.mem_cons_of_mem _ h))]
    have he : mass p (a w) = ∑ i ∈ s, (if i ∈ a w then p i else 0) := by
      rw [sum_ite_mem,inter_eq_right.mpr (hl w List.mem_cons_self)]
      rfl
    rw [he,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [cons]
    split <;> simp
    ring

theorem length_bound (hl : ∀ w ∈ l, (a w).Nonempty ∧ a w ⊆ s)
    {n : ℕ} (hn : ∀ i ∈ s, count a l i ≤ n) : l.length ≤ s.card*n := by
  have h : l.length ≤ ∑ i ∈ s, count a l i := by
    clear hn
    induction l with
    | nil => exact Nat.zero_le _
    | cons w l ih =>
      obtain ⟨⟨i,hi⟩,hs⟩ := hl w List.mem_cons_self
      have hu := ih fun _ h => hl _ (List.mem_cons_of_mem _ h)
      simp only [List.length_cons,cons,sum_add_distrib]
      exact Nat.add_le_add hu ((show 1 ≤ (if i ∈ a w then 1 else 0 : ℕ) by simp [hi]).trans
        (single_le_sum (f:=fun j => if j ∈ a w then 1 else 0) (fun _ _ => Nat.zero_le _) (hs hi)))
  exact h.trans ((sum_le_sum hn).trans_eq (by simp))

end Units

end
end R65.Stop
