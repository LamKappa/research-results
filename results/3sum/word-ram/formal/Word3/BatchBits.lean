import Word3.BatchDecode

/-! Recover the right name, its owner test and the shift used by the
combined address. The shift is computed on the entire spliced name. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.DenseJob
open Orbit Probe Probe.Axes Ram ReadTable Word3.Stream.Rates
open scoped Classical
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
  {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
variable {Q : X → Task T w} {u : (x : X) → (Q x).Chunk}

omit [Fact p.Prime] in
theorem digit_origin {d : X → ℕ} {r : (x : X) → Direct p (d x)}
    (h : Series C r) : Series C (N:=d) (fun x => origin (r x)) :=
  h.map (fun y => if y.val < 2^(Nat.log 2 p) then 0 else 1)

theorem digit_name {d : X → ℕ} {r : (x : X) → Direct p (d x)}
    (h : Series C r) : Series C (N:=fun x => ell p (d x)) (fun x => nameOf (r x)) := by
  have g := h.zip (digit_origin h) (fun y t => bitString (Nat.log 2 p) (y.val-originAt p t))
  exact g.flatten

theorem low {l j : X → ℕ} {g : (x : X) → Binary (l x)}
    (step : ∀ x, j x ≤ l x) (h : Series C g) :
    Series C (N:=j) (fun x => front (step x) (g x)) := by
  constructor
  intro Y E π em i hi
  exact h.get em (fun y => ⟨(i y).val,(i y).isLt.trans_le (step _)⟩) hi

theorem high {l j : X → ℕ} {g : (x : X) → Binary (l x)}
    (step : ∀ x, j x ≤ l x) (h : Series C g) (a : NatFast C j) :
    Series C (N:=fun x => l x-j x) (fun x => back (step x) (g x)) := by
  constructor
  intro Y E π em i hi
  apply h.get em (fun y => ⟨(i y).val+j (π y),by
    have h : (i y).val < l (π y) - j (π y) := (i y).isLt
    omega⟩)
  exact hi.add (em.nat a)

theorem assemble {l j : X → ℕ} {v : (x : X) → Binary (l x-j x)}
    {b : (x : X) → Binary (j x)} (step : ∀ x, j x ≤ l x)
    (h : Series C v) (g : Series C b) (a : NatFast C j) :
    Series C (N:=l) (fun x => splice (step x) (v x) (b x)) := by
  have t := (g.append h a).cast (n:=l) (fun x => Nat.add_sub_of_le (step x))
  apply t.change
  intro x
  funext i
  unfold Series.resize splice
  split
  · rename_i hi
    have eq : Fin.cast (Nat.add_sub_of_le (step x)).symm i =
        Fin.castAdd (l x-j x) ⟨i.val,hi⟩ := Fin.ext rfl
    rw [eq,Fin.append_left]
  · rename_i hi
    have h' : i.val-j x < l x-j x := by omega
    have eq : Fin.cast (Nat.add_sub_of_le (step x)).symm i =
        Fin.natAdd (j x) ⟨i.val-j x,h'⟩ :=
      Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_gt hi)).symm
    rw [eq,Fin.append_right]

theorem Group.shifted (g : Group C Q u) (h : Interface C Q)
    {q : (x : X) → Binary (Q x).j} (h₁ : Series C q) :
    Series C (N:=fun x => (Q x).l) (fun x => (Q x).column (u x) (q x)) := by
  have hs := assemble (l:=fun x => (Q x).W) (j:=fun x => (Q x).j)
    (fun _ => Task.level _) g.back h₁ h.merge.read
  exact h.src.shift.action h.src.len hs

end Word3.DenseJob
