import RP.SF165.Stop.Units
import RP.SF167.Codec

/-! Explicit repeated copies, with occurrence multiplicities. -/

namespace R65.Stop.Units
noncomputable section
open Finset
open scoped Classical

variable {V W : Type} [DecidableEq V] {s b : Finset V} {l : List W} {w : W}
    {a : W → Finset V} {p : V → ℚ} {v : V} {d : V → ℕ} {c : ℚ}

theorem count_flat {I : Type} (l : List I) (f : I → List W) (a : W → Finset V) (i : V) :
    count a (l.flatMap f) i = (l.map fun j => count a (f j) i).sum := by
  induction l with
  | nil => simp [count]
  | cons j l ih => rw [List.flatMap_cons,append,ih,List.map_cons,List.sum_cons]

omit [DecidableEq V] in
theorem total_flat {I : Type} (l : List I) (f : I → List W) (g : W → ℚ) :
    total g (l.flatMap f) = (l.map fun j => total g (f j)).sum := by
  induction l with
  | nil => simp [total]
  | cons j l ih => rw [List.flatMap_cons,charge_append,ih,List.map_cons,List.sum_cons]

omit [DecidableEq V] in
theorem total_replicate (n : ℕ) (g : W → ℚ) (w : W) :
    total g (List.replicate n w) = (n:ℚ)*g w := by
  simp [total,nsmul_eq_mul]

theorem count_replicate (n : ℕ) (a : W → Finset V) (i : V) (w : W) :
    count a (List.replicate n w) i = if i ∈ a w then n else 0 := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [List.replicate_succ,cons,ih]
    split <;> simp

variable [QCode V]

def many (s : Finset V) (n : V → ℕ) (f : V → W) :=
  s.serial.flatMap fun i => List.replicate (n i) (f i)

omit [DecidableEq V] in
theorem many_of_mem {n : V → ℕ} {f : V → W} (hw : w ∈ many s n f) :
    ∃ i ∈ s, f i = w := by
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hw
  exact ⟨i,mem_serial.mp hi,(List.mem_replicate.mp hm).2.symm⟩

omit [DecidableEq V] in
theorem many_total (s : Finset V) (n : V → ℕ) (f : V → W) (g : W → ℚ) :
    total g (many s n f) = ∑ v ∈ s, (n v : ℚ) * g (f v) := by
  rw [many,total_flat,serial_sum]
  exact sum_congr rfl (fun _ _ => total_replicate ..)

theorem many_count {f : V → W} (hf : ∀ i ∈ s, a (f i) = {i})
    (n : V → ℕ) (hv : v ∈ s) : count a (many s n f) v = n v := by
  rw [many,count_flat,serial_sum,sum_eq_single_of_mem v hv]
  · rw [count_replicate,hf _ hv,ite_eq_left (mem_singleton_self _)]
  intro j hj hne
  rw [count_replicate,hf j hj,ite_eq_right (show v ∉ ({j}:Finset V) by simp [hne.symm])]

omit [QCode V] in
theorem scaled (l : List W) (n : ℕ) (a : W → Finset V) (i : V) :
    count a (l.flatMap fun w => List.replicate n w) i = n * count a l i := by
  induction l with
  | nil => simp [count]
  | cons w l ih =>
    rw [List.flatMap_cons,append,ih,cons,count_replicate,mul_add]
    split <;> simp [Nat.add_comm]

omit [QCode V] [DecidableEq V] in
theorem scaled_price (l : List W) (n : ℕ) (f : W → ℚ) :
    total f (l.flatMap fun w => List.replicate n w) = n * total f l := by
  induction l with
  | nil => simp [total]
  | cons w l ih => rw [List.flatMap_cons,charge_append,ih,charge_cons,total_replicate,mul_add]

end
end R65.Stop.Units
