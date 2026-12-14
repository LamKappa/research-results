import RealT4.Public

noncomputable section
namespace RealT4.Board

def guarded (x : Instance) (f : List Report) :=
  if empty x then [] else if 0 < unitScale x then f else marks x

theorem guarded_ok {x : Instance} {f : List Report}
    (h : empty x=false → 0 < unitScale x → Reports x f) : Reports x (guarded x f) := by
  by_cases he : empty x=true
  · rw [guarded,ite_eq_left he]; exact empty_reports he
  · have e := Bool.eq_false_iff.mpr he
    rw [guarded,ite_eq_right he]
    split
    · exact h e (by assumption)
    · exact flat_reports e (by assumption)

theorem guarded_length {x : Instance} {f : List Report} {a b : ℕ} (h : f.length ≤ a)
    (hb : (C x).length ≤ b) : (guarded x f).length ≤ a+b := by
  unfold guarded
  split_ifs
  · simp
  · omega
  · simpa [marks] using (hb.trans (Nat.le_add_left b a))

end RealT4.Board

namespace RealT4.Circuit
open RealT4.Board RealT4.Machine RealT4.Scale
variable {I X : Type} [Fmt X] {C : Context I X} {k : I → ℕ} {x : I → Instance}

def Public.dispatch (p : Public C k x) (ans : I → List Report)
    (ordinary : ∀ {J Y : Type} [Fmt Y] (D : Context J Y) (r : J → I)
      (_he : ∀ j, D.level j=C.level (r j)) (_hv : ∀ j, D.vol j=C.vol (r j))
      (_env : Eval D.unit (fun j => C.data (r j)))
      (_q : Public D (fun j => k (r j)) (fun j => x (r j)))
      (_z : Eval D.unit (fun _ => (0:ℝ)))
      (_live : ∀ j, Board.empty (x (r j))=false)
      (_tick : ∀ j, 0 < unitScale (x (r j))),
      Eval D (fun j => ans (r j))) :
    Eval C (fun i => guarded (x i) (ans i)) := by
  let zero : Eval C (fun i => Board.empty (x i)) := p.read.left.empty.or p.read.right.left.empty
  apply zero.test
  · let F := {i // Board.empty (x i)=true}
    let D := C.over (fun i : F => i.val)
    exact (D.nil Report).change (fun i => by simp [guarded,i.property])
  · let J := {i // Board.empty (x i)=false}
    let r := fun i : J => i.val
    let a := p.over r
    let H := (C.over r).zeroCtx
    let y := a.withZero
    let z := H.unit.use.right
    have he : ∀ j, 0 < (A (x (r j))).length := fun j => Board.nonempty j.property false
    apply a.read.left.givenZero a.lengthA he
    let sign := (Eval.free (C:=H) z).less
      (y.read.unitScale y.lengthA y.lengthB (Eval.free (C:=H) z))
    let active := fun j : J => decide ((0:ℝ)<unitScale (x (r j)))
    apply Eval.test (b:=active) (C:=H) sign
    · let G := {j : J // active j=true}
      let f := fun j : G => j.val
      let D := H.over f
      let u := y.over f
      have l : ∀ j : G, Board.empty (x (r (f j)))=false := fun j => j.val.property
      have t : ∀ j : G, 0 < unitScale (x (r (f j))) := fun j => of_decide_eq_true j.property
      let core := ordinary D (r ∘ f) (fun _ => rfl) (fun _ => rfl) D.unit.use.left u
        D.unit.use.right l t
      refine core.change ?_
      intro j
      change ans (r (f j)) = guarded (x (r (f j))) (ans (r (f j)))
      rw [guarded,l j,ite_eq_left (t j)]
      rfl
    · let F := {j : J // active j=false}
      let f := fun j : F => j.val
      let D := H.over f
      let u := y.over f
      have l : ∀ j : F, Board.empty (x (r (f j)))=false := fun j => j.val.property
      have t : ∀ j : F, ¬0 < unitScale (x (r (f j))) := fun j => of_decide_eq_false j.property
      let plain := u.read.marks u.lengthC D.unit.use.right u.access
      refine plain.eval.change ?_
      intro j
      change marks (x (r (f j))) = guarded (x (r (f j))) (ans (r (f j)))
      rw [guarded,l j,ite_eq_right (t j)]
      rfl

end RealT4.Circuit
