module

public import OFT.Shared
public import OFT.T5

/-! The no-estimate lower witness can use precisely the public list
1,2,...,m for every proposed smaller constant. Queries of the simulated
sequential rule receive only unit operations up to completion. -/
@[expose] public section

noncomputable section
namespace OFT
open scoped ENNReal
universe u

def units (m : ℕ) : Gaps := List.replicate m 1

theorem units_pos (m : ℕ) : Positive (units m) := rep_pos m one_pos

theorem units_int (m : ℕ) : Integral (units m) := by
  intro x hx
  rw [(List.mem_replicate.mp hx).2]
  exact NatTime.one

theorem units_term {m : ℕ} (hm : 1 ≤ m) : LTerm (units m) (m:ℝ) := by
  match m with
  | 0 => contradiction
  | 1 => exact Or.inl (by norm_num)
  | n+2 =>
    have h : units (n+2) = List.replicate (n+1) 1 ++ [1] :=
      List.replicate_add (n+1) 1 1
    have he := term_of_last h (by rw [rep_gap n zero_lt_one];norm_num)
    have hv : lastRatio (List.replicate (n+1) 1) 1 = ((n+2:ℕ):ℝ) := by
      rw [lastRatio,rep_gap n zero_lt_one,List.sum_replicate,nsmul_eq_mul]
      push_cast;rw [min_self];ring
    rwa [←hv]

theorem units_hard {m : ℕ} (hm : 1 ≤ m) (slot : Bool) (C : ℝ) (hc : C < m) :
    ∃ ι : Type, ∃ _ : Fintype ι, ∃ I : Menu ι, ∃ hv : I.Valid slot, I.Common (units m) ∧
      I.Hard.{u} slot C ∧ Menu.Interprets (steps slot false m 1) (M:=I) hv := by
  have hn : units m ≠ [] := by simp [units];omega
  obtain ⟨ι,ft,I,hv,hcom,hh⟩ := common_lower.{u} (slot:=slot) (units_pos m) hn
    (fun _ => units_int m) (units_term hm) hc
  have hb : I.Bounded m m := by
    intro i
    have he : (1:ℝ)::(units m).tail = units m := by
      cases m with
      | zero => contradiction
      | succ n => simp [units,List.replicate_succ]
    let t : Table m m := ⟨1,(units m).tail,by rw [he];exact units_pos _,
      by rw [he];simp [units],by rw [he];simp [units,List.sum_replicate,nsmul_eq_mul]⟩
    exact ⟨t,(hcom i).trans he.symm⟩
  have h' : ∀ h : I.Valid (steps slot false m (m:ℝ)).slot,
      Menu.Interprets (steps slot false m (m:ℝ)) h := fun h => Menu.step_interpret h hb false
  rw [show steps slot false m (m:ℝ) = steps slot false m 1 by simp [steps]] at h'
  exact ⟨ι,ft,I,hv,hcom,hh,h' hv⟩

theorem unit_lower {m : ℕ} (hm : 1 ≤ m) (slot : Bool) :
    ENNReal.ofReal (m:ℝ) ≤ randCR.{u} (steps slot false m 1) := by
  apply rand_lower
  intro C hc h Z
  obtain ⟨ι,ft,M,hv,_,hh,he⟩ := units_hard.{u} hm slot C h
  exact Menu.refutes Z hc hv hh he

end OFT
