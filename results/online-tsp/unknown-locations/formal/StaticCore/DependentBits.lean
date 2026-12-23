import StaticCore.Faithful
namespace OnlineRTSP.Bit
open Stack

variable {I J : Type} {n : I → Nat} {s : I → Expr} {A B : I → Type}
    [ca : ∀ i, Codec (A i)] [cb : ∀ i, Codec (B i)]
    {a a' : ∀ i, A i} {b : ∀ i, B i}

def Calc (n : I → Nat) (s : I → Expr) (a : ∀ i, A i) := PT n s (fun i => encode (a i))

theorem Calc.code (h : Calc n s a) : Ready n s (fun i => encode (a i)) := h

theorem Calc.same (h : Calc n s a) (e : ∀ i, a i=a' i) : Calc n s a' := by
  rw [←funext e];exact h

theorem Calc.bound (h : Calc n s a) : Bounded n (fun i => width (a i)) := PT.range h

theorem Calc.input (h : Calc n s a) : Bounded n (fun i => weight (s i)) := PT.domain h

theorem Calc.pull (h : Calc n s a) (p : J → I) {z : J → Expr}
    (ctx : Ready (fun j => n (p j)) z (fun j => s (p j))) :
    Calc (fun j => n (p j)) z (fun j => a (p j)) := h.code.pull p ctx

theorem Calc.pre (h : Calc n s a) (p : J → I) :
    Calc (fun j => n (p j)) (fun j => s (p j)) (fun j => a (p j)) := h.code.reindex p

theorem Calc.pair (h : Calc n s a) (g : Calc n s b) :
    Calc n s (fun i => (a i,b i)) := PT.pair h g
theorem Calc.fst {v : ∀ i, A i × B i} (h : Calc n s v) :
    Calc n s (fun i => (v i).1) := PT.fst (z:=fun i => encode (v i).2) h
theorem Calc.snd {v : ∀ i, A i × B i} (h : Calc n s v) :
    Calc n s (fun i => (v i).2) := PT.snd (y:=fun i => encode (v i).1) h
theorem Calc.cons (h : Calc n s a) {l : ∀ i, List (A i)} (f : Calc n s l) :
    Calc n s (fun i => a i::l i) := PT.pair h f
theorem Calc.singleton (h : Calc n s a) : Calc n s (fun i => [a i]) :=
  PT.pair h (PT.const h.input .tip)
theorem Calc.some (h : Calc n s a) : Calc n s (fun i => Option.some (a i)) :=
  PT.pair h (PT.const h.input .tip)

theorem Calc.ifThen {u : I → Bool} (c : Ready n s u) (h : Calc n s a) (g : Calc n s a') :
    Calc n s (fun i => if u i then a i else a' i) :=
  (PT.iteBoth (b:=u) c h g).same (fun i => by dsimp only;split <;> rfl)

theorem Calc.eq [∀ i, Faithful (A i)] [∀ i, DecidableEq (A i)]
    (h : Calc n s a) (g : Calc n s a') :
    Ready n s (fun i => decide (a i=a' i)) :=
  (h.code.exprEq g.code).same (fun i => by
    apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq]
    exact ⟨fun e => Faithful.inj e,congrArg encode⟩)

theorem Calc.asDisplay {l : ∀ i, List (A i)} (h : Calc n s l) :
    Display n s l (fun _ => encode) := by
  apply h.code.recode
  intro i;change encode (l i)=chain (((l i).map encode).map id)
  rw [List.map_id];rfl

theorem Display.calc {l : ∀ i, List (A i)} (h : Display n s l (fun _ => encode)) :
    Calc n s l := by
  apply PT.same h.values
  intro i;change chain (((l i).map encode).map id)=encode (l i)
  rw [List.map_id];rfl

theorem Calc.reverse {l : ∀ i, List (A i)} (h : Calc n s l) :
    Calc n s (fun i => (l i).reverse) := h.asDisplay.rev.calc

theorem Calc.append {l v : ∀ i, List (A i)} (h : Calc n s l) (g : Calc n s v) :
    Calc n s (fun i => (l i)++v i) :=
  Display.calc ((h.asDisplay.values.append g.asDisplay.values).same
    (a':=fun i => (l i++v i).map encode) (fun _ => List.map_append.symm))

theorem Calc.length {l : ∀ i, List (A i)} (h : Calc n s l) :
    Ready n s (fun i => (l i).length) := h.asDisplay.num.value

theorem Calc.use {X : Type} [Codec X] {v : I → X} (a : Calc n s v) : Ready n s v := a

theorem Ready.calc {X : Type} [Codec X] {v : I → X} (a : Ready n s v) : Calc n s v := a

end OnlineRTSP.Bit
