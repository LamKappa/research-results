import Candidate.DiscountMenu
namespace OnlineRTSP.Bit
open Stack Geo Network
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool : ∀ i, List (V i)} {se : ∀ i, List (Ball (V i))}
    {d : ∀ i, Space (V i)} {o x y : ∀ i, V i} {u v : ∀ i, Ball (V i)}
    {g : ∀ i, Graph (V i)} {a b : ∀ i, Stage (V i)} {T delta : I → Rat}


theorem Ready.positive {A : I → Rat} (v : Ready n s A) :
    Ready n s (fun i => decide (0<A i)) := (v.const 0).ratLt v

theorem Shown.positive {X Y : I → Type} [∀ i, Codec (Y i)] {u : ∀ i, List (X i)}
    {f : ∀ i, X i → Y i} (t : Shown n s u f) (c : ∀ i, X i → Rat)
    (go : ∀ {z : Visit u → Expr}, Calc (fun j => n j.i) z (fun j => f j.i j.a) →
       Ready (fun j => n j.i) z (fun j => s j.i) →
       Ready (fun j => n j.i) z (fun j => c j.i j.a)) :
    Shown n s (fun i => (u i).filter (fun a => decide (0<c i a))) f :=
  t.whereTrue _ (fun p ctx => (go p ctx).positive)

theorem Ground.openSelection (h : Ground n s d pool se)
    {timeline : ∀ i, List (Stage (V i))}
    (table : Shown n s timeline (fun i => frame (se i))) (endAt : Ready n s T) :
    Shown n s (fun i => (timeline i).filter (fun a => decide (0 < delay (d i) (pool i) (se i) a (T i))))
      (fun i => frame (se i)) := by
  refine table.positive (fun i a => Geo.delay (d i) (pool i) (se i) a (T i)) ?_
  intro z item ctx
  let p : Visit timeline → I := Visit.i
  have g := h.pull p ctx
  have v : Scan (fun j => n (p j)) z (fun j => se (p j)) (fun j => j.a) := item
  have w := endAt.pull p ctx
  have b := g.duration v w
  exact b

theorem Ground.samples (h : Ground n s d pool se) (t : Scan n s se a) (endAt : Ready n s T)
    (valid : ∀ i, Geo.Valid (d i) (se i) (a i)) (le : ∀ i, (a i).time ≤ T i) :
    Shown n s (fun i => Geo.samples (d i) (pool i) (se i) (a i) (T i))
      (fun i => frame (se i)) := by
  let stages := fun i => (List.range (allotment (pool i) (se i))).map
    (Geo.atStep (d i) (pool i) (se i) (a i) (T i))
  have table : Shown n s stages (fun i => frame (se i)) := by
    have t0 := h.steps.range.calc
    have u := t0.map (fun i k => frame (se i) (Geo.atStep (d i) (pool i) (se i) (a i) (T i) k)) (by
      intro z k ctx
      have p := h.pull Visit.i ctx
      have u := p.steps.part (d:=fun j => j.a) k.use (fun j => Nat.le_of_lt (List.mem_range.mp j.mem))
      exact p.atStep (t.pull Visit.i ctx) (endAt.pull Visit.i ctx) (fun _ => valid _)
        (fun _ => le _) u)
    apply u.same
    intro i;simp only [stages,List.map_map,Function.comp_def]
  exact h.openSelection table endAt

theorem Ground.band (h : Ground n s d pool se) (j : Nat) :
    Scan n s se (fun i => atBand (d i) (pool i) (se i) j) := by
  induction j with
  | zero => exact Scan.start h.seeds
  | succ j ih =>
    exact h.reach ih (h.seeds.code.const (Geo.scale (j+1)))
      (fun i => (band_valid (h.base i) (d i) j).1)
      (fun i => by rw [(band_valid (h.base i) (d i) j).2.2];exact scale_le (by omega))

theorem Ground.options (h : Ground n s d pool se) (j : Nat) :
    Shown n s (fun i => bandList (d i) (pool i) (se i) j) (fun i => frame (se i)) :=
  h.samples (h.band j) (h.seeds.code.const (Geo.scale (j+1)))
    (fun i => (band_valid (h.base i) (d i) j).1)
    (fun i => by rw [(band_valid (h.base i) (d i) j).2.2];exact scale_le (by omega))

def duo {V : Type} (se : List (Ball V)) (p : Stage V × Stage V) :=
  (frame se p.1,frame se p.2)

theorem Ground.sheet (h : Ground n s d pool se) (j : Nat) :
    Shown n s (fun i => Geo.sheet (d i) (pool i) (se i) j) (fun i => duo (se i)) :=
  (h.options j).cart (h.options (j+76))

theorem Ground.allBands (h : Ground n s d pool se) (J : Nat) :
    Shown n s (fun i => Geo.menu (d i) (pool i) (se i) J) (fun i => duo (se i)) := by
  suffices u : ∀ k : Nat,
      Shown n s (fun i => (List.range k).flatMap (Geo.sheet (d i) (pool i) (se i)))
        (fun i => duo (se i)) from u (J-76)
  intro k
  induction k with
  | zero => exact PT.const h.seeds.input .tip
  | succ k ih =>
    apply (ih.items.append (h.sheet k).items).same
    intro i
    simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.map_append]

end OnlineRTSP.Bit
