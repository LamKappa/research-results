import Word3.SourceKey

/-! A dictionary is usable in any larger context with the same live
array region. Signed index and mass queries use the same shifted keys. -/
set_option autoImplicit false
namespace Word3.Source
open Ram Carry Grouped Trie Trie.Model
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
  {κ h : ℕ} {N B s : X → ℕ} {v f : (x : X) → Fin (N x) → ℤ}

def indexValue (C : Context X) (κ : ℕ) {N : X → ℕ} (v : (x : X) → Fin (N x) → ℤ)
    (x : X) := Batch.earliest (N x) (codes κ C v x) 0

def sumValue (C : Context X) (κ : ℕ) {N : X → ℕ} (v f : (x : X) → Fin (N x) → ℤ)
    (x : X) := Batch.amount (N x) (codes κ C v x) (Instance.pad (f x)) 0

def Seats (C : Context X) (κ : ℕ) (N B : X → ℕ) (F : X → ℕ → ℤ) :=
  ∀ {x D m}, C.ready x D m →
    C.fence x ≤ B x ∧ Batch.span (B x) (N x) (depth κ (C.n x)) ≤ D.words ∧
      Present (B x) (depth κ (C.n x)) (1+N x*depth κ (C.n x)) (F x) m

structure Dictionary (C : Context X) (κ : ℕ) {N : X → ℕ}
    (v : (x : X) → Fin (N x) → ℤ) (B : X → ℕ) (F : X → ℕ → ℤ) : Prop where
  col : Column C κ v
  base : NatFast C B
  seats : Seats C κ N B F

abbrev First (C : Context X) (κ : ℕ) {N : X → ℕ}
    (v : (x : X) → Fin (N x) → ℤ) (B : X → ℕ) :=
  Dictionary C κ v B (indexValue C κ v)

abbrev Sums (C : Context X) (κ : ℕ) {N : X → ℕ}
    (v f : (x : X) → Fin (N x) → ℤ) (B : X → ℕ) :=
  Dictionary C κ v B (sumValue C κ v f)

variable {F : X → ℕ → ℤ} {a r : Y → ℤ}

theorem Dictionary.read (d : Dictionary C κ v B F) (e : Embeds E C π)
    (ha : Fast E a) (hv : ∀ y, (a y).natAbs ≤ C.n (π y)^κ)
    (he : ∀ y, F (π y) (shifted (C.n (π y)^κ) (a y)) = r y)
    (hr : Bound E.n (fun y => (r y).natAbs)) : Fast E r := by
  apply Model.read_table (F:=fun y => F (π y)) (e.nat d.base)
    ((depth_read κ d.col.scale).pull e) (e.bound d.col.count.word)
    (shifted_read ha (e.nat (d.col.scale.pow κ)) hv) _ (fun y => code_width (hv y)) he hr
  intro y dev z h
  obtain ⟨h₁,h₂,h₃⟩ := d.seats (e.ready h)
  exact ⟨(e.fence _).le.trans h₁,h₂,h₃⟩

theorem read_index (d : First C κ v B) (e : Embeds E C π)
    (ha : Fast E a) (hv : ∀ y, (a y).natAbs ≤ C.n (π y)^κ) :
    Fast E (fun y => position (v (π y)) (a y)) := by
  apply d.read e ha hv (fun y => earliest_eq (d.col.bound _) (hv y))
  apply (e.bound d.col.count.word).of_le
  intro y
  rw [←earliest_eq (d.col.bound _) (hv y)]
  exact Batch.earliest_bound .. 

theorem read_sum (d : Sums C κ v f B) (e : Embeds E C π)
    (ha : Fast E a) (hv : ∀ y, (a y).natAbs ≤ C.n (π y)^κ)
    (h : ℕ) (hw : ∀ x i, (f x i).natAbs ≤ (C.n x+2)^h) :
    Fast E (fun y => mass (v (π y)) (f (π y)) (a y)) := by
  apply d.read e ha hv (fun y => amount_eq (d.col.bound _) (hv y))
  have t : Bound C.n (fun x => (C.n x+2)^h) := ⟨h,fun _ => le_rfl⟩
  exact (e.bound (d.col.count.word.mul t)).of_le fun y => weight_le (hw _)

theorem first_slot (d : First C κ v B) (e : Embeds E C π)
    {i : (y : Y) → Fin (N (π y))} (hi : NatFast E (fun y => (i y).val)) :
    Fast E (fun y => position (v (π y)) (v (π y) (i y))) :=
  read_index d e (d.col.item e i hi) (fun _ => d.col.bound _ _)

theorem primary_test (d : First C κ v B) (e : Embeds E C π)
    {i : (y : Y) → Fin (N (π y))} (hi : NatFast E (fun y => (i y).val)) :
    Tests E (fun y => i y ∈ Collision.primaries (v (π y))) := by
  have one := hi.add (NatFast.const E 1)
  apply Tests.change (P:=fun y => position (v (π y)) (v (π y) (i y)) =
    ((i y).val+1:ℕ)) (Fast.eq (first_slot d e (i:=i) hi) one)
  intro y
  simp only [Nat.cast_add,Nat.cast_one,primary]

end Word3.Source
