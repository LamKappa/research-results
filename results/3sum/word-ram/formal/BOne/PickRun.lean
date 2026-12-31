import BOne.PickIndex

/-! On a logarithmic dimension the number of candidate rows is
polylogarithmic. The same compiled loop executes all tests. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 8200
set_option synthInstance.maxSize 8192
namespace BOne.MenuCode
open Word3 Word3.Ram Word3.Rank Word3.Rank.FieldRam BOne.Arrays
variable {X Y : Type} {C : Ram.Context X} {E : Ram.Context Y} {π : Y → X}
    {p K : ℕ} [hp : Fact p.Prime] {d n : X → ℕ}
    {r : (x : X) → Fin (n x) → Index p (d x) K}

variable {S T : X → ℕ} {q : (x : X) → Rank.Index p (d x) K → Bool}

def Checks (C : Ram.Context X) (p K : ℕ) [Fact p.Prime] (d S T : X → ℕ)
    (q : (x : X) → Rank.Index p (d x) K → Bool) :=
  ∀ ⦃Y : Type⦄ ⦃E : Ram.Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
    ∀ m : (y : Y) → Rank.Index p (d (π y)) K, NatFast E (fun y => serial (m y)) →
      Arrays.Scalar E (S ∘ π) (T ∘ π) (fun y => flag (q (π y) (m y)))

theorem Checks.step (h : Checks C p K d S T q) :
    Iter.Step C (fun x => height p (d x) K) (fun x => 1+S x)
      (fun x _ => T x+1) (M:=fun _ => 1) (track q) := by
  intro Y E π e i hi old
  have m := h e (fun y => atRow p _ K (i y).val)
    (hi.change fun y => (encode (i y).isLt).symm)
  have z : Paid E (fun y => 1+S (π y)) (fun y => T (π y)+1)
      (M:=fun _ => 1) (fun y => track q (π y) (i y).val) := by
    refine Arrays.Scalar.bind m (W:=fun _ => 1) (L:=fun _ => 1) (.const E 1) ?_
    intro Z H ρ j v
    refine paid (NatFast.const H 1) ?_
    intro R B σ b l hl
    have now := j.chain b
    have guard := flag_read (b.value v)
    have prev := old now l hl
    exact (Ram.Fast.ite guard (now.value hi) prev).change fun x =>
      (advance _ K (q (π (ρ (σ x)))) (i (ρ (σ x)))).symm
  exact z.code

def pickSpace (S : X → ℕ) (x : X) := 1+(1+S x)

theorem Checks.read (h : Checks C p K d S T q) (w : Width C d) :
    Arrays.Scalar C (pickSpace S) T (fun x => (serial (pick (q x)):ℤ)) := by
  let N := fun x => height p (d x) K
  have z : Can C (pickSpace S) (fun _ => 1)
      (N:=fun _ => 1) (Iter.first N (track q)) := by
    refine Can.enlarge (S:=fun _ => 1) (T:=fun _ => 1) ?_
      (fun _ => Nat.le_add_right ..) (fun _ => le_rfl)
    refine pointwise (NatFast.const C 1) ?_
    intro Y E π e j _
    exact (Ram.Fast.const E 0).change fun _ => (start q _ _).symm
  have sm := track_safe (q:=q) w
  have run := Iter.uniform (U:=fun x => T x+1) (S:=fun x => 1+S x) (L:=fun _ => 1)
    (height_read p K w) (NatFast.const C 1) (fun _ => Nat.le_add_right ..) sm z h.step
  have cmd : Can C (pickSpace S) T (N:=fun _ => 1) (Iter.last (track q)) := by
    refine run.tiny (((height_short p K w).mul (.const _ 3)).add (.const _ 2)) ?_
    intro x
    let a := height p (d x) K
    change 1+a*(T x+1+1+1)+1 ≤ (T x+1)*(a*3+2)
    have v : T x+1+1+1 ≤ (T x+1)*3 := by omega
    apply (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left a v) 1) 1).trans
    rw [Nat.mul_add (T x+1) (a*3) 2,Nat.mul_left_comm a]
    omega
  have done : Paid C (pickSpace S) T (M:=fun _ => 1) (Iter.last (track q)) := by
    obtain ⟨k,r⟩ := sm
    exact ⟨fun _ => Nat.le_add_right ..,⟨k,fun x => r x 0 (Nat.zero_le _)⟩,cmd⟩
  exact done.replace fun x _ => congrArg (fun m => (serial m:ℤ)) (picked (d x) K (q x))

end BOne.MenuCode
