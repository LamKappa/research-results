import RP.SF165LP.MatrixDefs

/-! A prefix-free word over the old child alphabet addresses each new
slot. The proof gives a simultaneous extension of arbitrary child values. -/
namespace R65.Journal
noncomputable section
open R67 R67.Matrix
open scoped Classical

variable {E D : Type}

private def trail : R67.Matrix.Id E D → List Bool
  | .child d i => decide (d.val = 1) :: trail i
  | _ => []

private theorem trail_map (bs : List Bool) (i : Key E D) :
    trail ((bs.map bitCode).foldr R67.Matrix.Id.child i) = bs ++ trail i := by
  induction bs with
  | nil => rfl
  | cons b l ih =>
    cases b <;> simp only [List.map_cons,List.foldr_cons,trail,ih,List.cons_append] <;> rfl

private theorem same_tail (ds : List R67.Slot) {x y : Key E D}
    (h : ds.foldr R67.Matrix.Id.child x = ds.foldr R67.Matrix.Id.child y) :
    x = y := by
  induction ds with
  | nil => exact h
  | cons d l ih => exact ih (R67.Matrix.Id.child.inj h).2

def belowKey (p : Sale.Slot × Key E D) : Key E D :=
  (bits p.1).foldr R67.Matrix.Id.child p.2

theorem belowKey_injective : Function.Injective (belowKey (E:=E) (D:=D)) := by
  rintro ⟨j,i⟩ ⟨k,u⟩ h
  change (bits j).foldr R67.Matrix.Id.child i = (bits k).foldr R67.Matrix.Id.child u at h
  have ht := congrArg trail h
  rw [bits,bits,trail_map,trail_map] at ht
  have he : j = k := Fin.ext (R67.Wire.nat_sep ht).1
  subst k
  exact congrArg (fun v => (j,v)) (same_tail (bits j) h)

theorem emb_injective {j k : Sale.Slot} {i u : Key E D} (h : emb j i = emb k u) :
    j = k ∧ i = u := by
  have hs : (j,i) = (k,u) := belowKey_injective (R67.Matrix.Id.child.inj h).2
  exact Prod.mk.inj hs

def assemble (X x : E → ℚ) (f : D → E → ℚ) (w : Mask D → ℚ) (A : ℚ)
    (kids : Sale.Slot → Values E D) : Values E D :=
  R67.Matrix.address X x f w A
    (fun _ => Function.extend belowKey (fun p => kids p.1 p.2) 0)

theorem assemble_child (X x : E → ℚ) (f : D → E → ℚ) (w : Mask D → ℚ) (A : ℚ)
    (kids : Sale.Slot → Values E D) (j : Sale.Slot) :
    assemble X x f w A kids ∘ emb j = kids j := by
  funext i
  exact belowKey_injective.extend_apply (fun p => kids p.1 p.2) 0 (j,i)

end
end R65.Journal
