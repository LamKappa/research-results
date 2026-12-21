import Word3.RankJob

/-! A straight-line register block. The integers in a transcript appear
only in the proof. The emitted code uses only its instruction list. -/

namespace Word3.Rank.Deploy
open Word3.Ram DotRam

def block : List Instr → Code
  | [] => .skip
  | i::rest => Raw.next i (block rest)

def Ready (I : Store) (r s w : ℕ) (m : Store) : List Instr → List ℤ → Prop
  | [], [] => True
  | i::rest, z::zs => i.access s r m ∧ i.value I m = z ∧ z.natAbs ≤ w ∧
      Ready I r s w (set m (i.dest m) z) rest zs
  | _, _ => False

def after (m : Store) : List Instr → List ℤ → Store
  | i::rest, z::zs => after (set m (i.dest m) z) rest zs
  | _, _ => m

theorem block_run {I : Store} {r s w : ℕ} {m : Store} {ins : List Instr} {zs : List ℤ}
    (ok : Ready I r s w m ins zs) :
    Run I r s w (block ins) m (after m ins zs) (ins.length*17+1) := by
  induction ins generalizing m zs with
  | nil =>
    cases zs with
    | nil => exact .skip
    | cons => contradiction
  | cons i is ih =>
    cases zs with
    | nil => contradiction
    | cons z zs =>
      obtain ⟨ha,hv,hz,tail⟩ := ok
      have run := Run.seq (atom_value ha hv hz) (ih tail)
      rw [List.length_cons,show (is.length+1)*17+1 = 16+(is.length*17+1)+1 by omega]
      exact run

def Fixed (i : ℕ) : Instr → Prop
  | .const j _ | .copy j _ | .input j _ | .load j _ | .bin j _ _ _ => i ≠ j
  | .store _ _ => False

theorem after_fixed {i : ℕ} {ins : List Instr} (h : ∀ a ∈ ins, Fixed i a)
    (m : Store) (zs : List ℤ) : after m ins zs i = m i := by
  induction ins generalizing m zs with
  | nil => cases zs <;> rfl
  | cons a l ih =>
    cases zs with
    | nil => rfl
    | cons z zs =>
      have h₁ := h a List.mem_cons_self
      have h₂ : ∀ a ∈ l, Fixed i a := fun t ht => h t (List.mem_cons_of_mem _ ht)
      rw [after,ih h₂]
      exact set_ne _ _ (by cases a <;> simp_all [Fixed,Instr.dest])

theorem read_nat {w : ℕ} {z : ℕ} (h : z ≤ w) : (z:ℤ).natAbs ≤ w := by
  simpa only [Int.natAbs_natCast] using h

theorem run_lift {I : Store} {r s w v t : ℕ} {x y : Store} {code : Code}
    (h : Run I r s w code x y t) (ht : t = v) :
    Run I r s w code x y v := ht ▸ h

end Word3.Rank.Deploy
