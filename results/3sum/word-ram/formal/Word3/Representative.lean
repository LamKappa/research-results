import Word3.SieveCommit

/-! Both an ordered list of distinct original positions and a dense
array of their zero-based representatives can be produced in linear
time up to a fixed power of the logarithm. -/
set_option autoImplicit false
namespace Word3.Source
open Ram Carry Grouped Trie Trie.Model
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
  {κ h : ℕ} {N B s : X → ℕ} {v f : (x : X) → Fin (N x) → ℤ}
variable {c : X → ℕ}

def isFirst {s : ℕ} (v : Fin s → ℤ) (i : Fin s) := representative v (v i) == some i

theorem first_filter (d : First C κ v B) : Sieve.Local C (fun x => isFirst (v x)) := by
  intro Y E π emb j hj
  apply Tests.change (P:=fun y => j y ∈ Collision.primaries (v (π y)))
    (primary_test d emb (i:=j) hj)
  intro y
  simp [Collision.primaries,isFirst]

theorem listing {r : X → ℕ} (d : First C κ v B) (l : Sieve.Layout C N c r) :
    Does C N (fun x D m y => C.ready x D y ∧ Sieve.Guard C N c r x m y ∧
      Rank.Deploy.Primaries y (c x) (r x) (v x)) := by
  have a := Sieve.compact l (fun x => isFirst (v x)) (first_filter d)
  exact a.imp fun _ h => ⟨h.ready,h.frame,h.count,fun i => h.data _ i.isLt⟩

def firstOf {l : ℕ} (v : Fin l → ℤ) (i : Fin l) : Fin l :=
  (representative v (v i)).getD i

theorem first_spec {l : ℕ} (v : Fin l → ℤ) (i : Fin l) :
    representative v (v i) = some (firstOf v i) ∧ v (firstOf v i) = v i ∧
      firstOf v i ∈ Collision.primaries v ∧ position v (v i) = ((firstOf v i).val:ℤ)+1 := by
  obtain ⟨a,h,he⟩ := rep_ok (key_mem v i)
  have q : firstOf v i = a := by simp [firstOf,h]
  rw [q]
  have hi : a ∈ Collision.primaries v := by simp [Collision.primaries,he,h]
  exact ⟨h,he,hi,by simp [position,h]⟩

theorem first_eval (d : First C κ v B) (e : Embeds E C π)
    {i : (y : Y) → Fin (N (π y))} (hi : NatFast E (fun y => (i y).val)) :
    NatFast E (fun y => (firstOf (v (π y)) (i y)).val) := by
  apply ((first_slot d e (i:=i) hi).sub (Fast.const E 1)).change
  intro y
  rw [(first_spec _ _).2.2.2,add_sub_cancel_right]

theorem dense {r : X → ℕ} (d : First C κ v B) (free : Fill.Free C r N)
    (hr : NatFast C r) :
    Does C N (Fill.Done C r (N:=N) (fun x i => ((firstOf (v x) i).val:ℤ))) := by
  apply Fill.start free hr d.col.count
  intro Y E π e j hj
  exact first_eval d e (i:=j) hj

end Word3.Source
