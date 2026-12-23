import Candidate.GridGrowth
namespace OnlineRTSP.Bit
open Stack Geo Network
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool : ∀ i, List (V i)} {se : ∀ i, List (Ball (V i))}
    {d : ∀ i, Space (V i)} {o x y : ∀ i, V i} {u v : ∀ i, Ball (V i)}
    {g : ∀ i, Graph (V i)} {a b : ∀ i, Stage (V i)} {T delta : I → Rat}


structure Ground (n : I → Nat) (s : I → Expr) (d : ∀ i, Space (V i))
    (pool : ∀ i, List (V i)) (se : ∀ i, List (Ball (V i))) : Prop where
  vertices : Pool n s pool
  metric : Apply n s (fun i => fare (d i))
  seeds : Calc n s se
  base : ∀ i, Basis (pool i) (se i)

omit dv fv in
theorem Ground.pull (h : Ground n s d pool se) (p : J → I) {z : J → Expr}
    (ctx : Ready (fun j => n (p j)) z (fun j => s (p j))) :
    Ground (fun j => n (p j)) z (fun j => d (p j)) (fun j => pool (p j)) (fun j => se (p j)) :=
  ⟨h.vertices.pull p ctx,h.metric.pull p ctx,h.seeds.pull p ctx,fun j => h.base (p j)⟩

theorem ground_seed (h : Pool n s pool) (metric : Apply n s (fun i => fare (d i))) (t : Ready n s T) :
    Ground n s d pool (fun i => Geo.seeds (d i) (pool i) (T i)) :=
  ⟨h,metric,h.seeds t metric,fun _ => basis_seed ..⟩

abbrev Label (V : Type) := Ball V
abbrev Frame (V : Type) := Rat × Stored.Table (Ball V) Rat × Stored.Table (Ball V) (Ball V)

def frame {V : Type} (se : List (Ball V)) (a : Stage V) : Frame V :=
  (a.time,Stored.save se a.rad,Stored.save se a.rep)

def Scan (n : I → Nat) (s : I → Expr) (se : ∀ i, List (Ball (V i))) (a : ∀ i, Stage (V i)) :=
  Calc n s (fun i => frame (se i) (a i))

omit dv fv in
theorem Scan.pull (t : Scan n s se a) (p : J → I) {z : J → Expr}
    (ctx : Ready (fun j => n (p j)) z (fun j => s (p j))) :
    Scan (fun j => n (p j)) z (fun j => se (p j)) (fun j => a (p j)) :=
  Calc.pull t p ctx

omit dv fv in
theorem Scan.time (t : Scan n s se a) : Ready n s (fun i => (a i).time) := (Calc.fst t).use

theorem Scan.index (t : Scan n s se a) (v : Calc n s u) (m : ∀ i, u i ∈ se i) :
    Ready n s (fun i => (a i).rad (u i)) ∧ Calc n s (fun i => (a i).rep (u i)) := by
  have x := (Calc.snd t).fst.lookup (v.code.const (0:Rat)).calc v
  have y := (Calc.snd t).snd.lookup v v
  exact ⟨x.use.same (fun i => Stored.saved _ (m i) _),y.same (fun i => Stored.saved _ (m i) _)⟩

omit dv fv in
theorem Ground.mass (h : Ground n s d pool se) : Ready n s (fun i => Geo.mass (se i)) := by
  unfold Geo.mass
  apply h.seeds.sumOn
  intro J z p x ctx u;exact u.snd

theorem Ground.speed (h : Ground n s d pool se) (t : Scan n s se a) (z : Calc n s u)
    (m : ∀ i, u i ∈ se i) : Ready n s (fun i => Geo.speed (se i) (a i) (u i)) := by
  have what := (t.index z m).2
  have w := h.seeds.map (fun i j => if (a i).rep j=(a i).rep (u i) then j.2 else 0) (by
    intro code j ctx
    have rep := ((t.pull Visit.i ctx).index j (fun i => i.mem)).2
    exact ((rep.eq (what.pull Visit.i ctx)).ite j.snd.use (ctx.const (0:Rat))).calc.same
      (fun i => by simp))
  exact w.use.sum.same (fun i => by simp only [List.foldr_map];rfl)

omit dv fv in
theorem Scan.start (h : Calc n s se) :
    Scan n s se (fun i => Geo.start (V i)) := by
  have zero : Apply n s (fun i (_ : Ball (V i)) => (0:Rat)) := (h.code.const (0:Rat)).calc.constant
  have identity : Apply n s (fun i (v : Ball (V i)) => v) := fun ⦃_ _⦄ _ _ _ a => a
  exact (h.code.const (1:Rat)).calc.pair ((h.save zero).pair (h.save identity))

theorem Scan.inflate (t : Scan n s se a) (h : Ground n s d pool se) (duration : Ready n s delta) :
    Scan n s se (fun i => Geo.inflate (se i) (a i) (delta i)) := by
  have v := h.seeds.map (fun i u => (u,(a i).rad u+delta i*Geo.speed (se i) (a i) u))
    (by
      intro code pos ctx
      have q := t.pull Visit.i ctx
      have u := (q.index pos (fun j => j.mem)).1
      have r := (h.pull Visit.i ctx).speed q pos (fun j => j.mem)
      exact pos.pair (u.ratAdd ((duration.pull Visit.i ctx).ratMul r)).calc)
  exact (t.time.ratAdd duration).calc.pair (v.pair (Calc.snd t).snd)

theorem Scan.absorb (t : Scan n s se a) (q : Calc n s se)
    (x : Calc n s u) (y : Calc n s v) (m : ∀ i, u i ∈ se i) (k : ∀ i, v i ∈ se i) :
    Scan n s se (fun i => Geo.absorb (a i) (u i) (v i)) := by
  have left := (t.index x m).2
  have right := (t.index y k).2
  have table := q.map (fun i b => (b,(Geo.absorb (a i) (u i) (v i)).rep b)) (by
    intro code pos ctx
    have rep := ((t.pull Visit.i ctx).index pos (fun j => j.mem)).2
    have set := Calc.ifThen (rep.eq (right.pull Visit.i ctx)) (left.pull Visit.i ctx) rep
    exact pos.pair (set.same (fun j => by simp [Geo.absorb])))
  exact t.time.calc.pair ((Calc.snd t).fst.pair table)

end OnlineRTSP.Bit
