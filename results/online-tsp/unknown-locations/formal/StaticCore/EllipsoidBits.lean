import StaticCore.CostPace
namespace OnlineRTSP.Bit
open Stack Polytope

variable {I J : Type} {n : I → Nat} {s : I → Expr} {D : I → Type}
    [cd : ∀ i, Codec (D i)]
    {vs l : ∀ i, List (D i)} {x y : ∀ i, Vec (D i)}
    {M : ∀ i, Matrix (D i)} {R B K : I → Rat} {a : ∀ i, Ellipsoid (D i)}
    {u v : ∀ i, D i}


def Surface (n : I → Nat) (s : I → Expr) (M : ∀ i, Matrix (D i)) :=
  Apply n s (fun i (p : D i × D i) => M i p.1 p.2)

def shapeBits {A : Type} (vs : List A) (a : Ellipsoid A) :=
  (Stored.save vs a.center, Stored.grid vs a.shape)

def EllData (n : I → Nat) (s : I → Expr) (vs : ∀ i, List (D i))
    (a : ∀ i, Ellipsoid (D i)) :=
  Calc n s (fun i => shapeBits (vs i) (a i))

theorem Surface.pull (h : Surface n s M) (p : J → I) {z : J → Expr}
    (ctx : Ready (fun j => n (p j)) z (fun j => s (p j))) :
    Surface (fun j => n (p j)) z (fun j => M (p j)) := Apply.pull h p ctx

theorem Surface.entry (h : Surface n s M) (c : Calc n s u) (r : Calc n s v) :
    Ready n s (fun i => M i (u i) (v i)) := (Apply.atArg h (c.pair r)).use

theorem Surface.line (h : Surface n s M) (c : Calc n s u) :
    Apply n s (fun i => M i (u i)) := by
  intro J z p v ctx d
  exact ((h.pull p ctx).entry (c.pull p ctx) d).calc

theorem Surface.write (h : Surface n s M) (pool : Calc n s vs) :
    Calc n s (fun i => Stored.grid (vs i) (M i)) := by
  unfold Stored.grid;apply pool.save
  intro J z p u ctx d
  exact (pool.pull p ctx).save ((h.pull p ctx).line d)

theorem EllData.pull (h : EllData n s vs a) (p : J → I) {z : J → Expr}
    (ctx : Ready (fun j => n (p j)) z (fun j => s (p j))) :
    EllData (fun j => n (p j)) z (fun j => vs (p j)) (fun j => a (p j)) := Calc.pull h p ctx

theorem EllData.pack (pool : Calc n s vs)
    (c : Apply n s (fun i => (a i).center)) (q : Surface n s (fun i => (a i).shape)) :
    EllData n s vs a := (pool.save c).pair (q.write pool)

theorem Calc.dot (h : Calc n s l) (p : Apply n s x) (q : Apply n s y) :
    Ready n s (fun i => Polytope.dot (l i) (x i) (y i)) := by
  unfold Polytope.dot
  apply h.sumOn
  intro J z u a ctx t
  exact ((p u a ctx t).use.ratMul (q u a ctx t).use).calc

theorem Surface.mv (q : Surface n s M) (h : Calc n s l) (p : Apply n s x) :
    Apply n s (fun i => Polytope.mv (l i) (M i) (x i)) := by
  intro J z u v ctx t
  exact ((h.pull u ctx).dot ((q.pull u ctx).line t) (p.pull u ctx)).calc

theorem Surface.quad (q : Surface n s M) (h : Calc n s l) (p : Apply n s x) :
    Ready n s (fun i => Polytope.quad (l i) (M i) (x i)) :=
  h.dot p (q.mv h p)

theorem Surface.axis (q : Surface n s M) (h : Calc n s l) (p : Apply n s x)
    (r : Ready n s R) (b : Ready n s B) :
    Apply n s (fun i => Polytope.axis (l i) (M i) (x i) (R i) (B i)) := by
  intro J z u v ctx t
  have y := ((q.mv h p) u v ctx t).use
  exact ((b.pull u ctx).snap (y.ratDiv (r.pull u ctx))).calc

theorem Calc.every (h : Calc n s l) {test : ∀ i, D i → Bool} (f : Apply n s test) :
    Ready n s (fun i => (l i).all (test i)) := by
  have r := h.any (fun i a => !test i a) (fun v ctx => (f Visit.i (fun j => j.a) ctx v).use.not)
  exact r.not.same (fun i => by apply Bool.eq_iff_iff.mpr;simp)

theorem Surface.test (q : Surface n s M) (h : Calc n s l) (p : Apply n s x)
    (r : Ready n s R) (k : Ready n s K) :
    Ready n s (fun i => safeDirection (l i) (M i) (x i) (K i) (R i)) := by
  unfold safeDirection;apply h.every
  intro J z u v ctx t
  have y := (p u v ctx t).use
  have d := (q.pull u ctx).entry t t
  exact (y.magnitude.ratLe ((d.ratAdd (d.const 1)).ratAdd ((k.ratMul r).pull u ctx))).calc

variable [dd : ∀ i, DecidableEq (D i)] [fd : ∀ i, Faithful (D i)]

theorem EllData.center (h : EllData n s vs a) (pool : Pool n s vs) :
    Apply n s (fun i => (a i).center) :=
  pool.lookup (Calc.fst h) (pool.data.code.const (0:Rat)).calc

theorem EllData.matrix (h : EllData n s vs a) (pool : Pool n s vs) :
    Surface n s (fun i => (a i).shape) := by
  have nil : Calc n s (fun i => ([] : Stored.Table (D i) Rat)) :=
    PT.const pool.data.input .tip
  have rows := pool.lookup (f:=fun i x => Stored.save (vs i) ((a i).shape x)) (Calc.snd h) nil
  unfold Surface;intro J z p v ctx u
  have line := (rows.pull p ctx).atArg u.fst
  exact ((pool.pull p ctx).lookup line (ctx.const (0:Rat)).calc).atArg u.snd

theorem EllData.start (pool : Pool n s vs) (h : Calc n s l) (b : Ready n s B) :
    EllData n s vs (fun i => initial (D i) (l i).length (B i)) := by
  have v := h.length.radiusSq b
  apply EllData.pack pool.data
  · intro J z p x ctx _
    exact (ctx.const (0:Rat)).calc
  · unfold Surface;intro J z p x ctx y
    exact ((y.fst.eq y.snd).ite (v.pull p ctx) (ctx.const 0)).calc.same
      (fun t => by simp [Polytope.initial,scalar])

end OnlineRTSP.Bit
