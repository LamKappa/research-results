import RealT4.PairFields

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Board
variable {I X A Q : Type} [Fmt X] [Fmt A] [Fmt Q] {C : Context I X}

def keyOf (z : Pt) := pairKey z.1 z.2
theorem keyOf_eq {x y : Pt} : keyOf x=keyOf y ↔ x=y := by
  rw [keyOf,keyOf,pairKey_eq,Prod.ext_iff]

def rowID (C : Context I X) (A : Type) [Fmt A] : Field C (Row A) ℕ :=
  let a := (Field.self C (Row A)).k1
  a.k1.slotPair a.k2

/-- An anchored form enforces block and anchor coordinates on the *outer*
indices. Each direction can then be expanded independently. -/
def Form.anchor (F : Form C (Row A) (Row A) Q) (cell pt : Field C Q Pt) :
    Form C (Row A) (Row A) Q :=
  ((Form.matchL (Row A) (rowID C A) (cell.k1.slotPair pt.k1)).times
    (Form.matchR (Row A) (rowID C A) (cell.k2.slotPair pt.k2))).times F

theorem Form.anchor_eval (F : Form C (Row A) (Row A) Q) (cell pt : Field C Q Pt)
    (i : I) (x y : Row A) (q : Q) :
    (F.anchor cell pt).value i x y q =
      if x.1=((cell.val i q).1,(pt.val i q).1) ∧ y.1=((cell.val i q).2,(pt.val i q).2)
      then F.value i x y q else 0 := by
  rw [anchor,times_val,times_val,matchL_val,matchR_val]
  change (if keyOf x.1=keyOf ((cell.val i q).1,(pt.val i q).1) then (1:ℤ) else 0) *
      (if keyOf y.1=keyOf ((cell.val i q).2,(pt.val i q).2) then 1 else 0) * _ = _
  simp only [keyOf_eq]
  split_ifs <;> simp_all

omit [Fmt A] in
theorem collapse (fs : List Pt) (xs : List A) {z : Pt} (hn : fs.Nodup) (hz : z ∈ fs)
    (f : Row A → ℤ) (zero : ∀ x, x.1≠z → f x=0) :
    total (fs ×ˢ xs) f = total xs (fun x => f (z,x)) := by
  rw [total_prod, total_unique hn hz]
  exact fun y _ hy => total_zero (fun x _ => zero (y,x) hy)

theorem Form.anchor_total (F : Form C (Row A) (Row A) Q) (cell pt : Field C Q Pt)
    (i : I) (g : Grid) (xs : List A) (q : Q)
    (hc : fine (blocks g) (cell.val i q)) (hp : fine (side g) (pt.val i q)) :
    let s := fixedRows g ×ˢ xs
    tally s s ((F.anchor cell pt).value i) q =
      total (xs ×ˢ xs) (fun t =>
        F.value i (((cell.val i q).1,(pt.val i q).1),t.1)
                  (((cell.val i q).2,(pt.val i q).2),t.2) q) := by
  have h₁ := (fixed_mem (p:=((cell.val i q).1,(pt.val i q).1)) (g:=g)).mpr ⟨hc.1,hp.1⟩
  have h₂ := (fixed_mem (p:=((cell.val i q).2,(pt.val i q).2)) (g:=g)).mpr ⟨hc.2,hp.2⟩
  dsimp only [tally]
  rw [collapse _ _ (fixed_nd _) h₁, total_prod xs xs]
  · apply total_congr
    intro x _
    rw [collapse _ _ (fixed_nd _) h₂]
    · apply total_congr
      intro y _
      rw [anchor_eval,ite_eq_left ⟨rfl,rfl⟩]
    · intro y hy
      simp [anchor_eval,hy]
  · intro x hx
    exact total_zero (fun y _ => by simp [anchor_eval,hx])

omit [Fmt A] [Fmt Q] in
theorem tally_mul_diff (l : List A) (x y z : A → A → Q → ℤ) (q : Q) :
    tally l l (fun a b t => (x a b t-y a b t)*z a b t) q =
    tally l l (fun a b t => x a b t*z a b t) q -
    tally l l (fun a b t => y a b t*z a b t) q := by
  unfold tally
  simp_rw [sub_mul,total_minus]

omit [Fmt A] [Fmt Q] in
theorem tally_diff (l : List A) (x y : A → A → Q → ℤ) (q : Q) :
    tally l l (fun a b t => x a b t-y a b t) q = tally l l x q - tally l l y q := by
  unfold tally
  simp_rw [total_minus]

end RealT4.Circuit
