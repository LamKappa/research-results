import Candidate.BitEvents
namespace OnlineRTSP.Geo
open Network

variable {V : Type}
def support (d : Space V) (pool : List V) (se : List (Ball V)) (s : Stage V) (T : Rat) :=
  T::s.time::(se.map s.rad ++ se.map Prod.snd ++ (Network.complete pool).map (fare d))

def initialGrid (d : Space V) (pool : List V) (se : List (Ball V)) (s : Stage V) (T : Rat) :=
  Flow.common id (support d pool se s T)

theorem on_grid (d : Space V) (pool : List V) (se : List (Ball V)) (s : Stage V) (T : Rat) :
    let m := initialGrid d pool se s T
    FixedGrid m d pool se T ∧ StateGrid m se s := by
  intro m
  have z : 0<m := Flow.common_positive .. 
  have t (x) (v : x ∈ support d pool se s T) : Grid m x := Flow.scaled_entry id v
  refine ⟨⟨z,?_,?_,t _ (.head _)⟩,⟨z,t _ (.tail _ (.head _)),?_⟩⟩
  · intro a h
    exact t _ (.tail _ (.tail _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨a,h,rfl⟩)))))
  · intro x a y b
    exact t _ (.tail _ (.tail _ (List.mem_append_right _
      (List.mem_map.mpr ⟨(x,y),in_complete.mpr ⟨a,b⟩,rfl⟩))))
  · intro i h
    exact t _ (.tail _ (.tail _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨i,h,rfl⟩)))))

end OnlineRTSP.Geo
namespace OnlineRTSP.Bit
open Geo Stack Network
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool : ∀ i, List (V i)} {se : ∀ i, List (Ball (V i))}
    {d : ∀ i, Space (V i)} {o x y : ∀ i, V i} {u v : ∀ i, Ball (V i)}
    {g : ∀ i, Graph (V i)} {a b : ∀ i, Stage (V i)} {T delta : I → Rat}

theorem Ground.support (h : Ground n s d pool se) (t : Scan n s se a) (endAt : Ready n s T) :
    Ready n s (fun i => Geo.support (d i) (pool i) (se i) (a i) (T i)) := by
  have rad := h.seeds.map (fun i => (a i).rad) (fun v ctx =>
    ((t.pull Visit.i ctx).index v (fun j => j.mem)).1.calc)
  have size := h.seeds.map (fun _ => Prod.snd) (fun v _ => v.snd)
  have arcs := h.vertices.graph.data.vector h.metric
  exact endAt.cons (t.time.cons ((rad.use.append size.use).append arcs.use))

theorem Ground.origin (h : Ground n s d pool se) (t : Scan n s se a) (endAt : Ready n s T) :
    Ready n s (fun i => initialGrid (d i) (pool i) (se i) (a i) (T i)) := by
  have fn : Apply n s (fun _ => (id : Rat → Rat)) := fun ⦃_ _⦄ _ _ _ h => h
  exact (h.support t endAt).calc.common fn

theorem Ground.precision (h : Ground n s d pool se) (t : Scan n s se a) (endAt : Ready n s T)
    {k : I → Nat} (clock : Unary n s k) :
    Bounded n (fun i => Geo.precision (initialGrid (d i) (pool i) (se i) (a i) (T i))
      (se i) (T i) (k i)) := by
  have m := (h.origin t endAt).digits
  have step := ((Bounded.const _ 3).times m).plus (((t.time.const 2).ratMul h.mass).ratBound)
  exact (endAt.ratBound.plus h.mass.ratBound).plus
    ((Bounded.const _ 2).times (m.plus (clock.bound.times step)))

theorem Ground.atStep (h : Ground n s d pool se) (t : Scan n s se a) (endAt : Ready n s T)
    (valid : ∀ i, Geo.Valid (d i) (se i) (a i)) (le : ∀ i, (a i).time ≤ T i)
    {k : I → Nat} (clock : Unary n s k) :
    Scan n s se (fun i => Geo.atStep (d i) (pool i) (se i) (a i) (T i) (k i)) := by
  have v := ((Bounded.const n 8).times (h.precision t endAt clock)).plus (Bounded.const _ 7)
  have old := h.seeds.bound
  have limit := (v.plus (((foot old v).plus (foot old old)).plus (Bounded.const _ 1))).plus
    (Bounded.const _ 1)
  let run := fun i j => Geo.atStep (d i) (pool i) (se i) (a i) (T i) j
  apply clock.walk (fun i j => frame (se i) (run i j)) t limit
  · intro i j bound
    have ⟨f,g⟩ := on_grid (d i) (pool i) (se i) (a i) (T i)
    have cap := f.precise g (h.base i) (valid i) (le i) j
    have good := (stage_at (h.base i) (valid i) (le i) j).1
    let m := initialGrid (d i) (pool i) (se i) (a i) (T i)
    let P := Geo.precision m (se i) (T i) (k i)
    have prec : Geo.precision m (se i) (T i) j ≤ P := by
      have := Nat.mul_le_mul_right (advanceCost m (se i)) bound
      unfold P Geo.precision;omega
    have grow (x : Rat) (e : OnlineRTSP.width x ≤ Geo.precision m (se i) (T i) j) :
        width x ≤ 8*P+7 := by have := (rwidth x).2;omega
    have rc := grow _ cap.1
    have ra := saved_width (f:=(run i j).rad) (Nat.le_refl (width (se i)))
      (fun u ma => grow _ (cap.2 u ma))
    have rb := saved_width (f:=(run i j).rep) (Nat.le_refl (width (se i)))
      (fun u ma => width_mem (good.member u ma))
    rw [frame,width_pair,width_pair]
    exact Nat.add_le_add (Nat.add_le_add rc (Nat.add_le_add (Nat.add_le_add ra rb)
      (Nat.le_refl _))) (Nat.le_refl _)
  · intro J z p j _ ctx _ old
    exact (h.pull p ctx).tick (a:=fun q => run (p q) (j q)) old (endAt.pull p ctx)

omit dv fv in
theorem Ground.steps (h : Ground n s d pool se) :
    Unary n s (fun i => allotment (pool i) (se i)) :=
  let num := h.seeds.asDisplay.num
  (num.plus (num.times h.vertices.unary)).plus (v:=fun _ => 1) (h.seeds.code.const [()])

theorem Ground.reach (h : Ground n s d pool se) (t : Scan n s se a) (endAt : Ready n s T)
    (valid : ∀ i, Geo.Valid (d i) (se i) (a i)) (le : ∀ i, (a i).time ≤ T i) :
    Scan n s se (fun i => Geo.reach (d i) (pool i) (se i) (a i) (T i)) :=
  h.atStep t endAt valid le h.steps

end OnlineRTSP.Bit
