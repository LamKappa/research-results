import BOne.GroupTape

/-! Recover corrected counts and sums at a requested original
target. The zero term restores twice the weight of the triple
intersection. Signed comparisons use exact integer arithmetic. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288
namespace BOne.Single
open Word3 Word3.Ram BOne.Arrays
variable {κ w : ℕ}
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {n : X → ℕ} {a : X → Single} 
namespace Corrections
variable {i : (x : X) → (a x).Pos}

theorem read_entry (h : Dict.Lookup C (fun x => lookup (a x)))
    (j : Fin 5) {z : X → ℤ} (v : Ram.Fast C z) :
    Ram.Fast C (fun x => lookup (a x) (code j (z x))) :=
  h C.self (code_read (r:=fun _ => j) (.const _ j.val) v)

theorem counts (h : Source C n a κ w) (q : Dict.Lookup C (fun x => lookup (a x)))
    (hi : NatFast C (fun x => (i x).val)) {v : X → ℤ} (u : Ram.Fast C v) :
    Ram.Fast C (fun x => (a x).correction (i x) (fun _ => 1) (fun _ => 1) (v x)) := by
  have z := h.value C.self i hi
  have neg := ((Ram.Fast.const C 0).sub z).change (g:=fun x => -(a x).val (i x)) fun _ => zero_sub _
  have double := (Ram.Fast.const C (-2)).mul z
  have l := read_entry q 0 neg
  have r := read_entry q 2 double
  have p : Tests C (fun x => (a x).val (i x) = 0) := z.eq (.const _ 0)
  have y := (((u.sub l).sub r).sub r).add (Ram.Fast.ite p (.const _ 2) (.const _ 0))
  exact y.change fun x => count_eq (a x) (i x) (v x)

theorem sums (h : Source C n a κ w) (q : Dict.Lookup C (fun x => lookup (a x)))
    (hi : NatFast C (fun x => (i x).val)) {v : X → ℤ} (u : Ram.Fast C v) :
    Ram.Fast C (fun x => (a x).correction (i x) (a x).f (a x).g (v x)) := by
  have z := h.value C.self i hi
  have f := h.f C.self i hi
  have g := h.g C.self i hi
  have neg := ((Ram.Fast.const C 0).sub z).change (g:=fun x => -(a x).val (i x)) fun _ => zero_sub _
  have double := (Ram.Fast.const C (-2)).mul z
  have l := read_entry q 1 neg
  have r := read_entry q 3 double
  have t := read_entry q 4 double
  have p : Tests C (fun x => (a x).val (i x) = 0) := z.eq (.const _ 0)
  have add := Ram.Fast.ite p (((Ram.Fast.const C 2).mul f).mul g) (.const _ 0)
  have y := (((u.sub l).sub (f.mul r)).sub (t.mul g)).add add
  exact y.change fun x => mass_eq (a x) (i x) (v x)

end Corrections
end BOne.Single
