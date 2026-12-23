import StaticCore.DependentLoop
namespace OnlineRTSP.Bit
open Stack

variable {I : Type} {n : I → Nat} {s : I → Expr} {X A B : I → Type}
    [ca : ∀ i, Codec (A i)] [cb : ∀ i, Codec (B i)]
    {t : ∀ i, Option (X i)} {f : ∀ i, X i → A i}

theorem Calc.casesOf (h : Calc n s (fun i => (t i).map (f i)))
    (g : ∀ i, Option (X i) → B i)
    (nil : Calc n s (fun i => g i none))
    (yes : ∀ {J : Type} {z : J → Expr} (p : J → I) (x : ∀ j, X (p j)),
      (∀ j, t (p j)=Option.some (x j)) →
      Ready (fun j => n (p j)) z (fun j => s (p j)) →
      Calc (fun j => n (p j)) z (fun j => f (p j) (x j)) →
      Calc (fun j => n (p j)) z (fun j => g (p j) (Option.some (x j)))) :
    Calc n s (fun i => g i (t i)) := by
  have test : Ready n s (fun i => (t i).isSome) := h.isSome.same (fun i => by simp)
  apply Calc.byCase test
  · apply (nil.pre Subtype.val).same
    intro j;have e := j.property
    cases k : t j.val <;> first | rfl | simp [k] at e
  · let D := {i // (t i).isSome = true}
    let x := fun j : D => (t j.val).get j.property
    have e (j : D) : t j.val=Option.some (x j) := (Option.some_get j.property).symm
    have a : Calc (fun j : D => n j.val) (fun j => s j.val) (fun j => f j.val (x j)) := by
      apply Calc.unwrap
      apply (h.pre Subtype.val).same
      intro j;rw [e];rfl
    have ctx : Ready (fun j : D => n j.val) (fun j => s j.val) (fun j => s j.val) :=
      PT.id (h.input.reindex Subtype.val)
    exact (yes Subtype.val x e ctx a).same (fun j => by rw [←e])

theorem Calc.transformOpt (h : Calc n s (fun i => (t i).map (f i)))
    (g : ∀ i, X i → B i)
    (yes : ∀ {J : Type} {z : J → Expr} (p : J → I) (x : ∀ j, X (p j)),
      (∀ j, t (p j)=Option.some (x j)) →
      Ready (fun j => n (p j)) z (fun j => s (p j)) →
      Calc (fun j => n (p j)) z (fun j => f (p j) (x j)) →
      Calc (fun j => n (p j)) z (fun j => g (p j) (x j))) :
    Calc n s (fun i => (t i).map (g i)) :=
  h.casesOf (fun i z => z.map (g i)) (PT.const h.input .tip)
    (fun p x e ctx c => (yes p x e ctx c).some)

end OnlineRTSP.Bit
