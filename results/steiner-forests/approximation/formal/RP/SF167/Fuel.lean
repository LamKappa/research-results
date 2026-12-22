import RP.SF167.LoadHeight
namespace R67.Closure
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {a : X → X → Prop} {w : X → ℚ}
variable {s : State X} {u v x y : X} {t n : ℕ}


def pack (k i j : ℕ) := i*(k+1)+j
theorem before {i j k r t : ℕ} (hi : i<j) (hr : r≤k) : pack k i r < pack k j t := by
  have h := Nat.mul_le_mul_right (k+1) hi
  rw [Nat.succ_mul] at h
  unfold pack;omega
theorem closer {i j k r t : ℕ} (hi : i≤j) (hr : r<t) : pack k i r < pack k j t :=
  Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hi) hr
theorem bounded_pack {i j k : ℕ} (hi : i≤k) (hj : j≤k) : pack k i j ≤ pack k k k :=
  Nat.add_le_add (Nat.mul_le_mul_right _ hi) hj
def track (a : X → X → Prop) (s : State X) := pack (size X) (downhill a s).card (hot s)
def room (X : Type) [Fintype X] := pack (size X) (size X) (size X)
def fuel (a : X → X → Prop) (s : State X) :=
  pack (room X) (size X-altitude s) (track a s)
def limit (X : Type) [Fintype X] := pack (room X) (size X) (room X)

omit [DecidableEq X] in
theorem bounds (h : Legal a w s) :
    track a s ≤ room X ∧ fuel a s ≤ limit X := by
  obtain ⟨hh,_,hd⟩ := marks h
  have he := bounded_pack hd hh
  exact ⟨he,Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) he⟩

omit [DecidableEq X] in
theorem send_drops (h : Legal a w s) (hc : can s x) (hd : down a s x y) :
    fuel a (send s x y (amount a s x y)) < fuel a s := by
  apply closer le_rfl
  rcases (range hc.1 hd).2.1.eq_or_lt with he|he
  · exact closer (card_le_card (down_mono hd hc)) (chills hd hc he)
  exact before (loses hd hc he) (marks (pushed h hc hd)).1

theorem lift_drops (h : Legal a w s) (hc : can s x) (hn : ∀ y,¬down a s x y) :
    fuel a (up s x) < fuel a s := by
  have hs := rises h hc hn
  refine before ?_ (bounds hs).1
  have hh := (marks hs).2.1
  rw [heats_up] at hh ⊢
  omega

omit [Fintype X] [DecidableEq X] in
theorem nothing [QCode X] {A : Finset X} (hn : A.serial.head?=none) (x) : x ∉ A := by
  have hh := List.head?_eq_none_iff.mp hn
  rw [←mem_serial,hh]
  simp

variable [QCode X]
theorem descent (h : Legal a w s) :
    Legal a w (go a s) ∧
      ((go a s=s ∧ ∀ x,¬can s x) ∨ fuel a (go a s) < fuel a s) := by
  rw [go]
  cases he : (active s).serial.head? with
  | none =>
    exact ⟨h,Or.inl ⟨rfl,fun x hx => nothing he x (mem_filter.mpr ⟨mem_univ _,hx⟩)⟩⟩
  | some x =>
    have hc : can s x := (mem_filter.mp (mem_serial.mp (List.mem_of_mem_head? he))).2
    simp only
    cases hn : (moves a s x).serial.head? with
    | none =>
      have ht : ∀ y,¬down a s x y := fun y hy => nothing hn y (mem_filter.mpr ⟨mem_univ _,hy⟩)
      exact ⟨rises h hc ht,Or.inr (lift_drops h hc ht)⟩
    | some y =>
      have hd : down a s x y := (mem_filter.mp (mem_serial.mp (List.mem_of_mem_head? hn))).2
      exact ⟨pushed h hc hd,Or.inr (send_drops h hc hd)⟩

def rest (a : X → X → Prop) (w : X → ℚ) := (go a)^[limit X+1] (start w)
theorem halted (h : Legal a w s) (hf : fuel a s<n) :
    Legal a w ((go a)^[n] s) ∧ ∀ x,¬can ((go a)^[n] s) x := by
  induction n generalizing s with
  | zero => exact (Nat.not_lt_zero _ hf).elim
  | succ n ih =>
    obtain ⟨hh,⟨he,hn⟩|ht⟩ := descent h
    · rw [Function.iterate_fixed he]
      exact ⟨h,hn⟩
    rw [Function.iterate_succ_apply]
    exact ih hh (by omega)

theorem terminal (a : X → X → Prop) (w : X → ℚ) :
    Legal a w (rest a w) ∧ ∀ x,¬can (rest a w) x :=
  halted (initial a w) (Nat.lt_succ_of_le (bounds (initial a w)).2)

end
end R67.Closure
