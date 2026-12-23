import StaticCore.DependentBits
namespace OnlineRTSP.Bit
open Stack

variable {I : Type} {n : I → Nat} {s : I → Expr} {A B : I → Type}
    [ca : ∀ i, Codec (A i)] [cb : ∀ i, Codec (B i)]
    {l : ∀ i, List (A i)} {a : ∀ i, A i}

theorem Calc.map (h : Calc n s l) (f : ∀ i, A i → B i)
    (step : ∀ {z : Visit l → Expr},
        Calc (fun j => n j.i) z (fun j => j.a) →
        Ready (fun j => n j.i) z (fun j => s j.i) →
        Calc (fun j => n j.i) z (fun j => f j.i j.a)) :
    Calc n s (fun i => (l i).map (f i)) := by
  have t := h.asDisplay.transform (fun i a => encode (f i a)) (fun v ctx => step v ctx)
  apply Display.calc
  exact t.values.same (a':=fun i => ((l i).map (f i)).map encode) (fun i => by
    rw [List.map_map];rfl)

theorem Calc.filter (h : Calc n s l) (p : ∀ i, A i → Bool)
    (step : ∀ {z : Visit l → Expr},
        Calc (fun j => n j.i) z (fun j => j.a) →
        Ready (fun j => n j.i) z (fun j => s j.i) →
        Ready (fun j => n j.i) z (fun j => p j.i j.a)) :
    Calc n s (fun i => (l i).filter (p i)) :=
  (h.asDisplay.select p (fun v ctx => step v ctx)).calc

theorem Calc.any (h : Calc n s l) (p : ∀ i, A i → Bool)
    (step : ∀ {z : Visit l → Expr},
        Calc (fun j => n j.i) z (fun j => j.a) →
        Ready (fun j => n j.i) z (fun j => s j.i) →
        Ready (fun j => n j.i) z (fun j => p j.i j.a)) :
    Ready n s (fun i => (l i).any (p i)) :=
  h.asDisplay.any p (fun v ctx => step v ctx)

theorem Calc.head {l : ∀ i, List (A i)} (h : Calc n s l) :
    Calc n s (fun i => (l i).head?) := by
  apply PT.same h.asDisplay.values.headOpt
  intro i;dsimp only;cases l i <;> rfl

theorem Calc.rest (h : Calc n s l) :
    Calc n s (fun i => (l i).tail) := by
  apply Display.calc
  exact h.asDisplay.values.tail.same (a':=fun i => (l i).tail.map encode)
    (fun i => by cases l i <;> rfl)

theorem Calc.empty (h : Calc n s l) : Ready n s (fun i => (l i).isEmpty) :=
  h.asDisplay.values.isEmpty.same (fun i => by cases l i <;> rfl)

theorem Calc.headD (h : Calc n s l) (base : Calc n s a) :
    Calc n s (fun i => (l i).headD (a i)) := by
  apply PT.same (h.asDisplay.values.headD base.code)
  intro i;dsimp only;cases l i <;> rfl

theorem Calc.index (h : Calc n s l) {u : I → Nat} (pos : Ready n s u) :
    Calc n s (fun i => (l i)[u i]?) := by
  apply PT.same (h.asDisplay.values.index pos)
  intro i;dsimp only
  rw [List.getElem?_map];cases (l i)[u i]? <;> rfl

theorem Calc.optionList {o : ∀ i, Option (A i)} (h : Calc n s o) :
    Calc n s (fun i => (o i).toList) := by
  apply PT.same h
  intro i;dsimp only;cases o i <;> rfl

theorem Calc.isSome {o : ∀ i, Option (A i)} (h : Calc n s o) :
    Ready n s (fun i => (o i).isSome) :=
  h.optionList.empty.not.same (fun i => by cases o i <;> rfl)

theorem Calc.isNone {o : ∀ i, Option (A i)} (h : Calc n s o) :
    Ready n s (fun i => (o i).isNone) :=
  h.optionList.empty.same (fun i => by cases o i <;> rfl)

theorem Calc.getD {o : ∀ i, Option (A i)} (h : Calc n s o) (v : Calc n s a) :
    Calc n s (fun i => (o i).getD (a i)) :=
  (h.optionList.headD v).same (fun i => by cases o i <;> rfl)

theorem Calc.unwrap (h : Calc n s (fun i => Option.some (a i))) : Calc n s a :=
  PT.fst (z:=fun _ => .tip) h

theorem Calc.find (h : Calc n s l) (p : ∀ i, A i → Bool)
    (step : ∀ {z : Visit l → Expr},
        Calc (fun j => n j.i) z (fun j => j.a) →
        Ready (fun j => n j.i) z (fun j => s j.i) →
        Ready (fun j => n j.i) z (fun j => p j.i j.a)) :
    Calc n s (fun i => (l i).find? (p i)) := by
  apply (h.filter p step).head.same
  intro i
  induction l i with
  | nil => rfl
  | cons a l ih => cases e : p i a <;> simp [e,List.find?,ih]

theorem Calc.member [∀ i, DecidableEq (A i)] [∀ i, Faithful (A i)]
    (x : Calc n s a) (h : Calc n s l) : Ready n s (fun i => decide (a i ∈ l i)) := by
  have m := h.any (fun i v => decide (v=a i)) (fun v ctx => v.eq (x.pull Visit.i ctx))
  exact m.same (fun i => by apply Bool.eq_iff_iff.mpr;simp)

end OnlineRTSP.Bit
