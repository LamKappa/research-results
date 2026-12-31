import BOne.Scatter

/-! A single arbitrary destination, with a signed increment.
Its program reads the prior value only at the chosen address. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8500
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {B N M S T W L : X → ℕ} {f g a : (x : X) → Fin (M x) → ℤ}

def delta {m : ℕ} (j : Fin m) (w : ℤ) (i : Fin m) := if i=j then w else 0

theorem single_update {j : (x : X) → Fin (M x)} {r : X → ℤ}
    (addr : NatFast C (fun x => (j x).val)) (val : Ram.Fast C r) :
    Adds C (fun _ => 0) (fun _ => 1) (M:=M) (fun x => delta (j x) (r x)) := by
  refine ⟨?_,?_⟩
  · obtain ⟨k,hk⟩ := val.word
    refine ⟨k,fun x i => ?_⟩
    dsimp only [delta]
    split
    · exact hk _
    · exact Nat.zero_le _
  intro Y E π e b hb room a sm
  have p := forget E b a
  have u := e.chain p
  have old := from_hold sm hb (holding E b a).self (fun y => j (π y)) (u.nat addr)
  have cmd := Does.write ((p.nat hb).add (u.nat addr)) ((old.add (u.value val)).linear (fun _ => 1))
    (fun {x _ _} h => (Nat.add_lt_add_left (j (π x)).isLt _).trans_le h.2.2.1)
  apply cmd.imp
  intro y D m z g post
  let k := j (π y)
  have l : E.fence y ≤ b y := g.2.1
  have eq : Keep (Ram.set m (b y+k.val) (a y k+r (π y))) z E.first (E.fence y) := post
  have frame : Fill.Frame E b (band (M ∘ π) ((fun _ => 0) ∘ π)) y m z := by
    intro i hi he
    have h : i < b y ∨ b y+(M (π y)+0) ≤ i := he
    exact (eq _ hi).trans (set_ne _ _ (by omega))
  refine ⟨Arrays.ready room g.1 frame,frame,?_⟩
  intro i
  apply (eq _ (.inr (l.trans (Nat.le_add_right ..)))).trans
  change _ = a y i + delta k (r (π y)) i
  by_cases h : i=k
  · subst i;rw [set_same];simp [delta]
  · have ne : i.val ≠ k.val := fun t => h (Fin.ext t)
    rw [set_ne _ _ (by omega),g.2.2.2 i,delta,ite_eq_right h,add_zero]

theorem constant_one {r : X → ℤ} (h : Ram.Fast C r) :
    Adds C (fun _ => 0) (fun _ => 1) (M:=fun _ => 1) (single r) := by
  refine (single_update (M:=fun _ => 1) (j:=fun _ => 0) (.const C 0) h).replace ?_
  intro x i
  exact ite_eq_left (Subsingleton.elim i _)

theorem no_updates (C : Context X) (M : X → ℕ) :
    Adds C (fun _ => 0) (fun _ => 0) (M:=M) (fun _ _ => 0) := by
  refine ⟨⟨0,fun _ _ => Nat.zero_le _⟩,?_⟩
  intro Y E π e b hb room a sm
  refine ⟨.skip,0,0,0,?_⟩
  intro x D m z
  refine Achieves.skip ?_ |>.le (by simp [charge])
  exact ⟨z.data.1,fun _ _ _ => rfl,fun i => (z.data.2.2.2 i).trans (add_zero _).symm⟩

end BOne.Arrays
