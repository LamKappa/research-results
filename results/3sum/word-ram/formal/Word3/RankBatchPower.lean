import Word3.RankTrialSteps

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam Partition
variable {n j x s w : ℕ} {m : Store}

def times : Code :=
  .seq (.atom (.bin 2 .mul 2 0)) (.atom (.bin 1 .sub 1 3))

def powCount : Code :=
  Raw.next (.const 2 1) <| Raw.next (.const 3 1) (.loop 1 times)

theorem times_run (I : Store) (r : ℕ) (hs : 5 ≤ s)
    (hx : 0 < x) (hn : n ≤ w) (hw : x^(j+n) ≤ w) (base : m 0 = x)
    (left : m 1 = n) (res : m 2 = ↑(x^j)) (one : m 3 = 1) :
    ∃ out, Run I r s w (.loop 1 times) m out (n*37+3) ∧
      out 2 = ↑(x^(j+n)) ∧ ∀ i, 5 ≤ i → out i = m i := by
  induction n generalizing j m with
  | zero => exact ⟨m,.stop (by omega) (by simpa using left),res,fun _ _ => rfl⟩
  | succ n ih =>
    let u := set m 2 (↑(x^(j+1)) : ℤ)
    let v := set u 1 n
    have ru : Run I r s w (.atom (.bin 2 .mul 2 0)) m u 16 :=
      atom_value (i := .bin 2 .mul 2 0) (z := ↑(x^(j+1))) (by simp [Instr.access];omega)
        (by simp only [Instr.value,res,base,Op.eval,← Int.natCast_mul,pow_succ])
        (read_nat ((Nat.pow_le_pow_right hx (by omega : j+1 ≤ j+n.succ)).trans hw))
    have rv : Run I r s w (.atom (.bin 1 .sub 1 3)) u v 16 :=
      atom_value (i := .bin 1 .sub 1 3) (z := n) (by simp [Instr.access];omega)
        (by simp [u,Ram.set,Instr.value,Op.eval,left,one]) (read_nat (by omega))
    have fixed (i) (hi : i = 0 ∨ 2 < i) : v i = m i :=
      (set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))
    have he : j+n.succ = j+1+n := by omega
    rw [he] at hw ⊢
    obtain ⟨out,ro,read,keep⟩ := ih (m := v) (by omega) hw
      ((fixed _ (by decide)).trans base) (set_same _ _ _)
      ((set_ne _ _ (by decide)).trans (set_same _ _ _)) ((fixed _ (by decide)).trans one)
    rw [show n.succ*37+3 = 33+(n*37+3)+4 by omega]
    exact ⟨_,.next (by omega) (by rw [left];omega) (.seq ru rv) ro,
      read,fun i hi => (keep _ hi).trans (fixed _ (by omega))⟩

theorem powCount_run (I : Store) (r : ℕ) (hs : 5 ≤ s)
    (hx : 0 < x) (hn : n ≤ w) (hw : x^n ≤ w)
    (base : m 0 = x) (left : m 1 = n) :
    ∃ out, Run I r s w powCount m out (n*37+37) ∧ out 2 = ↑(x^n) ∧
      ∀ i, 5 ≤ i → out i = m i := by
  let u := set m 2 1
  let v := set u 3 1
  have h₁ : 1 ≤ w := (show 1 ≤ x^n from Nat.pow_pos hx).trans hw
  have ru : Run I r s w (.atom (.const 2 1)) m u 16 :=
    atom_value (i := .const 2 1) (z := 1) (by simp [Instr.access];omega) rfl (by simpa using h₁)
  have rv : Run I r s w (.atom (.const 3 1)) u v 16 :=
    atom_value (i := .const 3 1) (z := 1) (by simp [Instr.access];omega) rfl (by simpa using h₁)
  obtain ⟨out,ro,read,keep⟩ := times_run (m := v) (j := 0) I r hs hx hn
    (by simpa using hw) (by simp [v,u,Ram.set,base]) (by simp [v,u,Ram.set,left])
    (by simp [v,u,Ram.set]) (set_same _ _ _)
  refine ⟨_,run_lift (.seq ru (.seq rv ro)) (by omega),by simpa using read,?_⟩
  exact fun i hi => (keep _ hi).trans ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)))

end Word3.Rank.Deploy.Job
