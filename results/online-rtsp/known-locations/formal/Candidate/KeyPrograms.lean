import Candidate.InitialPrice
namespace OnlineRTSP.Bit
open Stack Route
variable {I J : Type} {n : I → Nat} {s : I → Expr} {A B : I → Type}
    [ca : ∀ i, Codec (A i)] [cb : ∀ i, Codec (B i)]
    {l : ∀ i, List (A i)} {k : I → Nat} {p : ∀ i, A i → Bool}

theorem Calc.blank (h : Calc n s l) : Calc n s (fun i => ([] : List (A i))) :=
  PT.const h.input .tip

theorem Calc.lists (h : Calc n s l) (K : Nat) :
    Calc n s (fun i => listsFrom (l i) K) := by
  induction K with
  | zero => exact h.blank.singleton
  | succ K ih =>
    simp only [listsFrom]
    apply h.blank.cons
    apply h.flatMap
    intro z a ctx
    apply (ih.pull Visit.i ctx).map
    intro y v e
    exact (a.pull Visit.i e).cons v

theorem Unary.bins (fuel : Unary n s k) : Ready n s (fun i => Route.bins (k i)) :=
  (fuel.plus (v:=fun _ => 1) (fuel.value.const [()])).range

theorem Calc.bestIn (h : Calc n s l) {f : ∀ i, A i → Rat} (price : Apply n s f) :
    Calc n s (fun i => cheapestIn (f i) (l i)) := by
  exact h.listCases (fun i => cheapestIn (f i)) h.blank
    (fun p _ _ _ ctx b t => (t.cheapest b (price.pull p ctx)).singleton)

theorem Calc.shelf [∀ i, DecidableEq (B i)] [∀ i, Faithful (B i)]
    (h : Calc n s l) {keys : ∀ i, List (B i)}
    {g : ∀ i, A i → B i} {price : ∀ i, A i → Rat}
    (slots : Calc n s keys) (code : Apply n s g) (cost : Apply n s price) :
    Calc n s (fun i => Route.shelf (keys i) (g i) (price i) (l i)) := by
  unfold Route.shelf
  apply slots.flatMap
  intro z tag ctx
  have cmp := code.pull Visit.i ctx
  apply Calc.bestIn _ (cost.pull Visit.i ctx)
  apply (h.pull Visit.i ctx).filter
  intro y u sub
  exact ((cmp.pull Visit.i sub).atArg u).eq (tag.pull Visit.i sub)

theorem Calc.everyWith (h : Calc n s l) (g : ∀ i, A i → Bool)
    (step : ∀ {z : Visit l → Expr}, Calc (fun j => n j.i) z (fun j => j.a) →
      Ready (fun j => n j.i) z (fun j => s j.i) →
      Ready (fun j => n j.i) z (fun j => g j.i j.a)) :
    Ready n s (fun i => (l i).all (g i)) := by
  have r := h.any (fun i a => !g i a) (fun v ctx => (step v ctx).not)
  exact r.not.same (fun i => by apply Bool.eq_iff_iff.mpr;simp)

theorem Calc.keys (h : Calc n s l) {N M : I → Nat} (count : Unary n s N)
    (budget : Unary n s M) (rank : Nat) :
    Calc n s (fun i => Route.keys (l i) rank (N i) (room (l i) (N i) (M i))) := by
  have cp := ((h.code.const [false,true]).calc.cart (h.cart h)).lists rank
  have pay := ((count.plus h.asDisplay.num).times budget).bins.calc
  exact cp.cart (count.bins.calc.cart (pay.cart (pay.cart (pay.cart pay))))

end OnlineRTSP.Bit
