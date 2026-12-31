import BOne.RoleFlip

/-! Exchange of list roles preserves positions, including repeated
entries. Restore witness components in their original order. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
namespace BOne.Roles
open Word3 Finset

variable (x : Instance) (c : Fin x.c)

theorem mem_match (i : Fin x.a) (j : Fin x.b) :
    (i,j) ∈ x.matchesAt c ↔ x.A i + x.B j = x.C c := by
  simp [Instance.matchesAt]

theorem mem (i : Fin x.a) (j : Fin x.b) :
    (j,i) ∈ (turn x).matchesAt c ↔ (i,j) ∈ x.matchesAt c := by
  exact (mem_match (turn x) c j i).trans
    ((iff_of_eq (congrArg (fun z => z = x.C c) (Int.add_comm (x.B j) (x.A i)))).trans
      (mem_match x c i j).symm)

theorem amount :
    ((turn x).matchesAt c).card = (x.matchesAt c).card := by
  refine card_bij' (fun ij _ => ij.swap) (fun ij _ => ij.swap) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  · exact fun ij h => (mem x c ij.2 ij.1).mp h
  · exact fun ij h => (mem x c ij.1 ij.2).mpr h

theorem weighted :
    (∑ ij ∈ (turn x).matchesAt c, (turn x).f ij.1 * (turn x).g ij.2) =
      ∑ ij ∈ x.matchesAt c, x.f ij.1*x.g ij.2 := by
  refine sum_bij' (fun ij _ => ij.swap) (fun ij _ => ij.swap) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Int.mul_comm ..)
  · exact fun ij h => (mem x c ij.2 ij.1).mp h
  · exact fun ij h => (mem x c ij.1 ij.2).mpr h

def reorder (y : Ram.Store) : Ram.Store := fun i =>
  if i % 4 = 2 then y (i+1) else if i % 4 = 3 then y (i-1) else y i

theorem words (y : Ram.Store) (k : ℕ) :
    reorder y (4*k) = y (4*k) ∧ reorder y (4*k+1) = y (4*k+1) ∧
      reorder y (4*k+2) = y (4*k+3) ∧ reorder y (4*k+3) = y (4*k+2) := by
  unfold reorder
  split_ifs <;> first | exact ⟨rfl,rfl,rfl,rfl⟩ | omega

theorem output {y : Ram.Store} (hy : (turn x).Rows y) : x.Rows (reorder y) := by
  intro k
  obtain ⟨a,b,c,d⟩ := words y k.val
  obtain ⟨i,j,v,t,g⟩ := hy k
  rw [a,b,c,d]
  refine ⟨i.trans (congrArg Nat.cast (amount x k)),j.trans (weighted x k),?_,?_,?_⟩
  · rw [v]
    apply not_congr
    constructor
    · rintro ⟨u,v,h⟩;exact ⟨v,u,(Int.add_comm ..).trans h⟩
    · rintro ⟨u,v,h⟩;exact ⟨v,u,(Int.add_comm ..).trans h⟩
  · exact fun h => ⟨(t h).2,(t h).1⟩
  · intro h
    obtain ⟨u,v,ht,ha,hb⟩ := g h
    exact ⟨v,u,(Int.add_comm ..).trans ht,hb,ha⟩

theorem exchange_output {y : Ram.Store} : (turn x).Rows y ↔ x.Rows (reorder y) := by
  refine ⟨output x,?_⟩
  intro h
  have a := output (turn x) (y:=reorder y) h
  have e : reorder (reorder y) = y := by
    funext i
    unfold reorder
    split_ifs <;> first | rfl | omega | (congr 1;omega)
  rw [e] at a
  exact a

end BOne.Roles
