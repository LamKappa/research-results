import BOne.ChildRun

/-! Compute every padded word of a child input with the original
indices intact, and zero every cell in its charged work interval. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288
namespace BOne.Single
open Word3 Word3.Ram BOne.Arrays
variable {κ w : ℕ}
namespace Child
open Word3.Ram.Relocate Word3.Probe.Link
variable (A : Child κ w)
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {n B : X → ℕ} {u : X → Instance}

structure Source (C : Context X) (n : X → ℕ) (u : X → Instance) : Prop where
  size : NatFast C n
  lengthA : NatFast C (fun x => (u x).a)
  lengthB : NatFast C (fun x => (u x).b)
  lengthC : NatFast C (fun x => (u x).c)
  left : Fill.Local C (fun x => (u x).a) (fun x => (u x).A)
  right : Fill.Local C (fun x => (u x).b) (fun x => (u x).B)
  targets : Fill.Local C (fun x => (u x).c) (fun x => (u x).C)
  f : Fill.Local C (fun x => (u x).a) (fun x => (u x).f)
  g : Fill.Local C (fun x => (u x).b) (fun x => (u x).g)

theorem Source.pull (r : Source C n u) (e : Embeds E C π) :
    Source E (n ∘ π) (u ∘ π) :=
  ⟨e.nat r.size,e.nat r.lengthA,e.nat r.lengthB,e.nat r.lengthC,fun a => r.left (e.chain a),
    fun a => r.right (e.chain a),fun a => r.targets (e.chain a),fun a => r.f (e.chain a),
    fun a => r.g (e.chain a)⟩

theorem padding {M i : X → ℕ} {f : (x : X) → Fin (M x) → ℤ} (m : NatFast C M)
    (g : Fill.Local C M f) (a : NatFast C i) :
    Ram.Fast C (fun x => Instance.pad (f x) (i x)) := by
  let P := fun x => i x < M x
  refine Ram.Fast.cases (P:=P) (a.lt m) ?_ ?_
  · have e := C.enter P
    exact (g e (fun y => ⟨i y.1,y.2⟩) (e.nat a)).change fun y =>
      by rw [Instance.pad,dite_eq_left y.2]
  · exact (Ram.Fast.const _ 0).change fun y => by rw [Instance.pad,dite_eq_right y.2]

theorem Source.payload (r : Source C n u) {i : X → ℕ} (j : NatFast C i) :
    Ram.Fast C (fun x => (u x).tape (n x+2) (i x+4)) := by
  let w := fun x => n x+2
  have a : NatFast C w := r.size.add (.const C 2)
  have t (b : ℕ) : NatFast C (fun x => b*w x) := (NatFast.const _ b).mul a
  have first := padding (f:=fun x => (u x).A) r.lengthA r.left j
  have second := padding (f:=fun x => (u x).f) r.lengthA r.f (j.sub a)
  have third := padding (f:=fun x => (u x).B) r.lengthB r.right (j.sub (t 2))
  have fourth := padding (f:=fun x => (u x).g) r.lengthB r.g (j.sub (t 3))
  have last := padding (f:=fun x => (u x).C) r.lengthC r.targets (j.sub (t 4))
  exact Ram.Fast.ite (P:=fun x => i x < w x) (j.lt a) first
    (Ram.Fast.ite (P:=fun x => i x < 2*w x) (j.lt (t 2)) second
     (Ram.Fast.ite (P:=fun x => i x < 3*w x) (j.lt (t 3)) third
      (Ram.Fast.ite (P:=fun x => i x < 4*w x) (j.lt (t 4)) fourth last)))

theorem Source.word (r : Source C n u) {i : X → ℕ} (j : NatFast C i) :
    Ram.Fast C (fun x => (u x).tape (n x+2) (i x)) := by
  have eq (b : ℕ) : Tests C (fun x => i x = b) := j.eq (.const C b)
  have h := Ram.Fast.ite (eq 0) (r.size.add (.const C 2))
    (Ram.Fast.ite (eq 1) r.lengthA (Ram.Fast.ite (eq 2) r.lengthB
      (Ram.Fast.ite (eq 3) r.lengthC (r.payload (j.sub (.const C 4))))))
  refine h.change ?_
  intro x
  dsimp only
  generalize i x = k
  match k with
  | 0 | 1 | 2 | 3 => rfl
  | y+4 => simp only [Nat.add_sub_cancel,
      ite_eq_right (show y+4≠0 by omega),ite_eq_right (show y+4≠1 by omega),
      ite_eq_right (show y+4≠2 by omega),ite_eq_right (show y+4≠3 by omega)]

theorem Source.gate (r : Source C n u) : NatFast C (fun x => Child.gate (n x)) :=
  (NatFast.const C 9).add ((NatFast.const C 4).add ((NatFast.const C 5).mul (r.size.add (.const C 2))))

theorem Source.blank (r : Source C n u) {i : X → ℕ} (j : NatFast C i) :
    Ram.Fast C (fun x => tape (n x) (u x) (i x)) := by
  have neg : Tests C (fun x => i x < 9) := j.lt (.const C 9)
  have lo : Tests C (fun x => 9 ≤ i x) := neg.not.change fun _ => Nat.not_lt
  have hi : Tests C (fun x => i x < Child.gate (n x)) := j.lt r.gate
  exact Ram.Fast.ite (P:=fun x => i x=0) (j.eq (.const _ 0)) r.gate
    (Ram.Fast.ite (lo.and hi) (r.word (j.sub (.const C 9))) (.const C 0))

end Child
end BOne.Single
