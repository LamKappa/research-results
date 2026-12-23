import StaticCore.BitTables
namespace OnlineRTSP.Bit
open Stack
variable {I : Type} {n : I → Nat} {s : I → Expr} {A B : I → Type}
    [ca : ∀ i, Codec (A i)] [cb : ∀ i, Codec (B i)]
    {l : ∀ i, List (A i)} {a : ∀ i, A i}

theorem Calc.listCases (h : Calc n s l) (g : ∀ i, List (A i) → B i)
    (nil : Calc n s (fun i => g i []))
    (more : ∀ {J : Type} {z : J → Expr} (p : J → I) (x : ∀ j, A (p j)) (v : ∀ j, List (A (p j))),
      (∀ j, l (p j)=x j::v j) →
      Ready (fun j => n (p j)) z (fun j => s (p j)) →
      Calc (fun j => n (p j)) z x → Calc (fun j => n (p j)) z v →
      Calc (fun j => n (p j)) z (fun j => g (p j) (x j::v j))) :
    Calc n s (fun i => g i (l i)) := by
  apply Calc.byCase h.empty
  · let D := {i // (l i).isEmpty=false}
    have ne (j : D) : l j.val≠[] := by
      have e := j.property;intro z;rw [z] at e;contradiction
    let x := fun j : D => (l j.val).head (ne j)
    let v := fun j : D => (l j.val).tail
    have e (j : D) : l j.val=x j::v j := (List.cons_head_tail (ne j)).symm
    have first : Calc (fun j : D => n j.val) (fun j => s j.val) x := by
      apply Calc.unwrap
      apply (h.pre Subtype.val).head.same
      intro j;rw [e];rfl
    have ctx : Ready (fun j : D => n j.val) (fun j => s j.val) (fun j => s j.val) :=
      PT.id (h.input.reindex Subtype.val)
    exact (more Subtype.val x v e ctx first (h.pre Subtype.val).rest).same (fun j => by rw [←e])
  · apply (nil.pre Subtype.val).same
    intro j
    have e := j.property
    rw [List.isEmpty_iff.mp e]

theorem Calc.flat {t : ∀ i, List (List (A i))} (h : Calc n s t) :
    Calc n s (fun i => (t i).flatten) := by
  have u := h.asDisplay.transform (fun _ v => v.map encode)
    (fun a _ => (Calc.asDisplay (l:=fun j : Visit t => j.a) a).values)
  apply Display.calc
  exact u.values.flatten.same (a':=fun i => (t i).flatten.map encode)
    (fun i => by rw [List.map_flatten])

theorem Calc.flatMap (h : Calc n s l) (f : ∀ i, A i → List (B i))
    (step : ∀ {z : Visit l → Expr},
        Calc (fun j => n j.i) z (fun j => j.a) →
        Ready (fun j => n j.i) z (fun j => s j.i) →
        Calc (fun j => n j.i) z (fun j => f j.i j.a)) :
    Calc n s (fun i => (l i).flatMap (f i)) :=
  (h.map f step).flat.same (fun _ => List.flatMap_def.symm)

theorem cheapest_next {X : Type} (c : X → Rat) (a : X) (v : List X) (b : X) :
    cheapest c a (v++[b]) = if c (cheapest c a v) ≤ c b then cheapest c a v else b := by
  induction v generalizing a with
  | nil => rfl
  | cons x v ih => rw [List.cons_append,cheapest,cheapest,ih]

theorem Calc.cheapest (h : Calc n s l) (base : Calc n s a) {c : ∀ i, A i → Rat}
    (price : Apply n s c) :
    Calc n s (fun i => OnlineRTSP.cheapest (c i) (a i) (l i)) := by
  apply h.scan (fun i v => OnlineRTSP.cheapest (c i) (a i) v) base
  · apply ((base.cons h).bound.reindex Visit.i).le
    intro j
    apply width_mem
    have e := cheapest_mem (c j.i) (a j.i) j.prev
    rw [j.eq]
    rcases List.mem_cons.mp e with eq|m
    · exact List.mem_cons.mpr (.inl eq)
    · exact .tail _ (List.mem_append_left _ m)
  · intro z u prev ctx
    have charges := price.pull Visit.i ctx
    have cheaper := (charges.atArg prev).use.ratLe (charges.atArg u).use
    exact (Calc.ifThen cheaper prev u).same (fun j => by
      rw [cheapest_next];simp only [decide_eq_true_eq])

end OnlineRTSP.Bit
