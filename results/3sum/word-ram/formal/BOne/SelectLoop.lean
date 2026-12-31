import BOne.MenuSteps

/-! A complete menu search through all coordinates. A single
scratch region is reused for every candidate of every coordinate. -/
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
variable {S T : X → ℕ}
    {v : (x : X) → ℕ → Fin (n x) → Rank.Index p (d x) K}
    {test : (x : X) → Fin (n x) → Rank.Index p (d x) K → Bool}

def jobSpace (S n : X → ℕ) (x : X) := n x + (n x + pickSpace S x)

theorem bounds (w : Width C d) (v : (x : X) → ℕ → Fin (n x) → Rank.Index p (d x) K) :
    Iter.Safe C n (current n v) := by
  obtain ⟨k,h⟩ := (height_read p K w).word
  refine ⟨k,fun x i _ j => ?_⟩
  simp only [current,table,Int.natAbs_natCast]
  exact (below _).le.trans (h _)

private theorem work (a b : ℕ) : a+a*(b+a+a+1)+1 ≤ (b+1)*((a+1)^2*2) := by
  have e : (b+1)*((a+1)^2*2) =
      a+a*(b+a+a+1)+1 + (2*b*a^2 + 3*b*a + 2*b + 2*a + 1) := by ring
  rw [e];exact Nat.le_add_right ..

theorem Schedule.run (h : Schedule C p K d n S T v test)
    (w : Width C d) (l : Width C n) :
    Paid C (jobSpace S n) T (M:=n) (fun x => table (v x (n x))) := by
  have z : Can C (jobSpace S n) n (Iter.first n (current n v)) := by
    refine Can.enlarge (S:=n) (T:=n) ?_ (fun _ => Nat.le_add_right ..) (fun _ => le_rfl)
    refine pointwise l.read ?_
    intro Y E π e j _
    exact (Ram.Fast.const E 0).change fun _ => by
      simp [Iter.first,current,h.init,table,zero]
  have sm := bounds w v
  have run := Iter.uniform (U:=fun x => T x+n x) (S:=fun x => n x+pickSpace S x)
    (L:=n) l.read l.read (fun _ => Nat.le_add_right ..) sm z (h.turn w l)
  have cmd : Can C (jobSpace S n) T (Iter.last (current n v)) :=
    run.tiny (((l.short.tiny.add (Tiny.const _ 1)).pow 2).mul (.const _ 2)) fun _ => work _ _
  have result : Paid C (jobSpace S n) T (Iter.last (current n v)) := by
    obtain ⟨j,r⟩ := sm
    exact ⟨fun _ => Nat.le_add_right ..,⟨j,fun x => r x 0 (Nat.zero_le _)⟩,cmd⟩
  exact result.replace fun _ _ => by simp [Iter.last,current]

theorem installed (h : Paid C S T (M:=n) (fun x => table (r x))) {W L M : X → ℕ}
    {f : (x : X) → Fin (M x) → ℤ} (hw : NatFast C W)
    (go : ∀ ⦃Y : Type⦄ ⦃E : Ram.Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      Codes E p K (d ∘ π) (n ∘ π) (fun y => r (π y)) →
      Paid E (W ∘ π) (L ∘ π) (M:=M ∘ π) (fun y => f (π y))) :
    Paid C (fun x => W x+S x) (fun x => T x+L x) f := by
  refine h.use (L:=L) hw ?_
  intro Y E π e y
  exact go e ⟨y⟩

end BOne.MenuCode
