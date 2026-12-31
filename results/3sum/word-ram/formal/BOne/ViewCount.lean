import BOne.MemFilter

/-! Counting visits by tag is exactly counting valid observations,
including repetitions at different displacements. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Join
open Word3 Word3.Ram BOne.Seven BOne.Size BOne.Arrays BOne.Emitter BOne.Screen Finset
variable {p m J b n : ℕ} [hp : Fact p.Prime] (T : Certificate p m J b)
variable (D : Seven.Data p m n) (P : Certificate.Dye p m n)
    (d : ShiftWord p m J n) (t : Tag p m n)

open Finset
def packed : (Σ t : Tag p m n, Seen T d t) ≃ Looks T.L d where
  toFun z := looks T d z.1 z.2
  invFun w := ⟨fun i => (w i).1,fun i => (w i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def kept := ∑ v : Seen T d t, if keep T D P d t v then (1:ℕ) else 0

theorem kept_all :
    ∑ d ∈ T.Active n, ∑ t, kept T D P d t =
      (chosen T.book (T.Active n) D P).card := by
  have e : (chosen T.book (T.Active n) D P).card =
      ∑ a : Visible T.L (T.Active n), if a ∈ chosen T.book (T.Active n) D P then 1 else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter]
    simp
  rw [e,Fintype.sum_sigma,←Finset.sum_attach (T.Active n)]
  refine sum_congr rfl fun d _ => ?_
  rw [←Equiv.sum_comp (packed T d.1),Fintype.sum_sigma]
  refine sum_congr rfl fun t _ => sum_congr rfl fun v _ => ?_
  let a : Visible T.L (T.Active n) := ⟨d,looks T d.1 t v⟩
  have z : a ∈ chosen T.book (T.Active n) D P ↔ keep T D P d.1 t v := by
    unfold chosen
    exact select_iff
  change (if keep T D P d.1 t v then (1:ℕ) else 0) =
    if a ∈ chosen T.book (T.Active n) D P then 1 else 0
  simp [z]

theorem sum_seen :
    (∑ t, Fintype.card (Seen T d t)) = (T.pane d).views := rfl

theorem sum_missing :
    (∑ t, Fintype.card (Missing T d t)) = (T.pane d).missing := rfl

theorem sum_length :
    (∑ t, length T d t) = (T.pane d).missing * Fintype.card (PairSite p m n) := by
  rw [←sum_missing,sum_mul]
  exact sum_congr rfl fun _ _ => length_eq .. 

end BOne.Join
