import Candidate.Offline2087.FillWidth
import Candidate.Offline2087.StateProgram

namespace Offline2087.Distribution
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit
variable {I : Type} {n : I → Nat} {s : I → Expr} {A : I → Type}
    [ct : ∀ i, Codec (A i)] {l : ∀ i, Table (A i)}
    {p : ∀ i, A i → Bool} {f : ∀ i, A i → A i} {t : I → Rat}
    {x : ∀ i, A i × Rat} {D : I → Nat}

theorem mass_code (h : Calc n s l) (a : Apply n s p) :
    Ready n s (fun i => mass (l i) (p i)) := by
  apply h.sumOn (f:=fun i v => if p i v.1 then v.2 else 0)
  intro J y k r ctx val
  have q := (a.pull k ctx).atArg val.fst
  exact (q.use.ite val.snd.use (ctx.const 0)).calc

theorem one_code (h : Calc n s x) (a : Apply n s p) (g : Apply n s f)
    (b : Ready n s t) :
    Calc n s (fun i => fill (p i) (f i) (t i) [x i]) := by
  have z := h.fst
  have w := h.snd.use
  have empty := b.ratLe (b.const 0)
  have active := (a.atArg z).use
  have full := w.ratLe b
  have new := g.atArg z
  have pair := (new.pair b.calc).cons (z.pair (w.ratSub b).calc).singleton
  have use := Calc.ifThen full (new.pair w.calc).singleton pair
  apply (Calc.ifThen empty h.singleton (Calc.ifThen active use h.singleton)).same
  intro i
  generalize x i=r
  rcases r with ⟨v,w⟩
  simp only [fill,decide_eq_true_eq]

omit ct in
theorem tablePoly {w m b : I → Nat} (h : Bounded n w) (l : Bounded n m)
    (k : Bounded n b) : Bounded n (fun i => tableCap (w i) (m i) (b i)) := by
  have z := ((Bounded.const n 1).plus ((Bounded.const n 2).times k))
  have t := ((Bounded.const n 8).times z).plus (Bounded.const n 7)
  exact ((((h.plus t).plus (Bounded.const n 1)).plus (Bounded.const n 1)).times l).plus
    (Bounded.const n 1)

omit ct in
theorem fillPoly {w m b t : I → Nat} (h : Bounded n w) (l : Bounded n m)
    (k : Bounded n b) (u : Bounded n t) :
    Bounded n (fun i => fillCap (w i) (m i) (b i) (t i)) := by
  have z := (Bounded.const n 1).plus ((Bounded.const n 2).times k)
  have x := (((Bounded.const n 8).times ((u.plus z).plus (Bounded.const n 1))).plus
    (Bounded.const n 7))
  exact (x.plus (tablePoly h (l.plus (Bounded.const n 1)) k)).plus (Bounded.const n 1)

theorem fill_code (h : Calc n s l) (a : Apply n s p) (g : Apply n s f)
    (b : Ready n s t) (dn : ∀ i, 0 < D i) (dp : Bounded n (fun i => digits (D i)))
    (bank : ∀ i, IntegralAt (D i) (t i)) (valid : ∀ i, normalized (l i))
    (small : ∀ i, fine (D i) (l i)) :
    Calc n s (fun i => fill (p i) (f i) (t i) (l i)) := by
  let G := fun i => run (p i) (f i) (t i)
  have nil : Calc n s (fun i => ([] : Table (A i))) := PT.const h.input .tip
  have first : Calc n s (fun i => G i []) :=
    (b.ratSub (b.const 0)).calc.pair nil
  have M : Calc n s (fun i => mapped (l i) (f i)) :=
    h.map (fun i v => f i v.1) (fun v ctx => (g.pull Visit.i ctx).atArg v.fst)
  have bound := fillPoly (h.bound.plus M.bound) h.asDisplay.num.bound dp b.ratBound
  have out : Calc n s (fun i => G i (l i)) := by
    apply h.scan G first
    · apply (bound.reindex Visit.i).le
      intro j
      apply fill_size _ _ _ (dn j.i) (bank j.i) (valid j.i) (small j.i)
      rw [j.eq];exact List.sublist_append_left ..
    · intro y x past ctx
      have t₀ := past.fst.use
      have step := one_code x (a.pull Visit.i ctx) (g.pull Visit.i ctx) t₀
      have k := ((a.pull Visit.i ctx).atArg x.fst).use
      have next := t₀.ratSub (k.ite x.snd.use (k.const 0))
      apply (next.calc.pair (past.snd.append step)).same
      intro j
      have sub : j.prev.Sublist (l j.i) := by rw [j.eq];exact List.sublist_append_left ..
      have ok := (earlier sub (valid j.i).1).1
      simp only [G,run,fill_append _ _ _ _ _ ok]
      apply Prod.ext
      · unfold mass
        rw [sum_append]
        change _ = t j.i-(_+((if p j.i j.a.1 then j.a.2 else 0)+0))
        dsimp only;grind
      · rfl
  exact out.snd
end Offline2087.Distribution
