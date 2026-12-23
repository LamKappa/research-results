import Candidate.AwardTime
namespace OnlineRTSP.Bit
open Stack Route Network Deterministic
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool X Y : ∀ i, List (V i)} {d : ∀ i, Space (V i)}
    {P : ∀ i, Rules (V i)} {N M : I → Nat} {a b : ∀ i, V i}
    {legs paths : ∀ i, Series (V i)} {p : ∀ i, Leg (V i)} {ticket : ∀ i, Route.Record (V i)}
    {z y : ∀ i, Plan (V i)} {rows : ∀ i, List (Plan (V i))} {bundle : ∀ i, Bundle (V i)}

variable {profit : ∀ i, V i → Rat} {required : ∀ i, V i → Bool}
    {rack : ∀ i, V i → Tariff} {entry : ∀ i, V i × Plan (V i)}
    {project : ∀ i, V i → V i} {time rate : I → Rat} {A : I → Launch}
    {r : ∀ i, V i → Rat}

variable {se : ∀ i, List (Geo.Ball (V i))} {t : ∀ i, Geo.Stage (V i)}


def PendingBits (n : I → Nat) (s : I → Expr) (r : ∀ i, V i → Rat) (time : I → Rat) :=
  Apply n s (fun i x => decide (time i<r i x))

theorem Calc.survivors (p : Calc n s pool) (o : Calc n s a) (f : Apply n s project)
    (done : Calc n s Y) :
    Calc n s (fun i => Geo.survivors (pool i) (a i) (project i) (Y i)) := by
  unfold Geo.survivors
  apply p.filter
  intro z v ctx
  apply Ready.and ((f Visit.i (fun j => j.a) ctx v).eq v)
  apply Ready.or (v.eq (o.pull Visit.i ctx))
  apply (p.pull Visit.i ctx).any
  intro t u c
  have seen := u.member ((done.pull Visit.i ctx).pull Visit.i c)
  have pr := (f.pull Visit.i ctx) Visit.i (fun j => j.a) c u
  exact (seen.not.and (pr.eq (v.pull Visit.i c))).same (fun j => by simp)

theorem Calc.needBack (p : Calc n s pool) (f : Apply n s project) (mask : PendingBits n s r time) :
    Apply n s (fun i => Geo.mustStay (pool i) (project i) (r i) (time i)) := by
  intro J z k x ctx v
  apply Ready.calc
  unfold Geo.mustStay
  apply (p.pull k ctx).any
  intro y u c
  have z1 := (f.pull k ctx) Visit.i (fun j => j.a) c u
  have z2 := (Apply.pull mask k ctx) Visit.i (fun j => j.a) c u
  exact (z1.eq (v.pull Visit.i c)).and z2.use

theorem Calc.waiters (p : Calc n s pool) (o : Calc n s a) (region : Calc n s X)
    (mask : PendingBits n s r time) :
    Calc n s (fun i => Geo.notReady (pool i) (r i) (time i) (a i) (X i)) := by
  unfold Geo.notReady
  apply p.filter
  intro z u c
  have pend := mask Visit.i (fun j => j.a) c u
  exact (u.eq (o.pull Visit.i c)).or ((u.member (region.pull Visit.i c)).and pend.use)

theorem Ground.faces (h : Ground n s d pool se) (stage : Scan n s se t) :
    Apply n s (fun i => Geo.face (d i) (pool i) (se i) (t i)) := by
  intro J z k x ctx v
  have q := (h.pull k ctx).house (stage.pull k ctx) v
  unfold Geo.face
  apply q.option (fun i u => (u.map (Geo.muAt (d (k i)) (pool (k i)) (se (k i)) (t (k i)))).getD 0)
  · exact (ctx.const (0:Rat)).calc
  · intro W y g a _ c item
    have ground := (h.pull k ctx).pull g c
    have reg := ground.cell ((stage.pull k ctx).pull g c) item
    exact (ground.vertices.price reg ground.metric).calc

theorem Ground.positiveCenters (h : Ground n s d pool se) (stage : Scan n s se t) (o : Calc n s a) :
    Calc n s (fun i => (Geo.backbone (d i) (pool i) (se i) (t i) (a i)).filter
      (fun x => decide (0 < Geo.face (d i) (pool i) (se i) (t i) x))) := by
  apply (h.spine stage o).filter
  intro z x ctx
  exact (ctx.const 0).ratLt (h.faces stage Visit.i (fun j => j.a) ctx x).use

end OnlineRTSP.Bit
