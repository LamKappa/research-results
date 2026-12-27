import Candidate.Offline2087.ListProgram

/-! Bit costs for the physical interpolation. The accumulator and the
remaining graph are bounded even on ill-formed inputs. -/
namespace Offline2087.Program
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
open Quota

section
variable {V : Type} [DecidableEq V]

theorem leftover (x : V) (g : Graph V) :
    (repeatN tourStep ([x],g,[]) (2*g.length+1)).2.1 =
      (trace g.length x g).left := by
  let z := trace g.length x g
  have t := depth_run g.length x g (Nat.le_refl _)
  have E : z.calls + 2*z.left.length=2*g.length+1 := t.2.1
  have start := t.2.2 [] []
  rw [List.append_nil] at start
  rw [←E,repeat_add]
  have eq : repeatN tourStep ([x],g,[]) z.calls=([],z.left,x::z.way) := start
  have done (k : Nat) : repeatN tourStep ([],z.left,x::z.way) k=([],z.left,x::z.way) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [repeatN,ih];rfl
  rw [eq,done]

theorem trace_count (x : V) (g : Graph V) {k : Nat} (r : g.length ≤ k) :
    (trace k x g).way.length+(trace k x g).left.length=g.length := by
  induction k generalizing x g with
  | zero => simp [trace]
  | succ k ih =>
    rw [trace];cases t : select x g with
    | none => simp
    | some pair =>
      obtain ⟨y,u⟩ := pair
      have count := (select_small t).2
      have a := ih y u (by omega)
      have b := ih x (trace k y u).left (by omega)
      simp only [splice,List.length_append,List.length_cons];omega

abbrev Store (V : Type) := Graph V × Graph V
def visitRoot (p : Store V) (x : V) : Store V :=
  let z := trace p.1.length x p.1
  (z.left,p.2++Network.moves x z.way)

theorem count_roots (H : List V) (g : Store V) :
    let q := H.foldl visitRoot g
    q.1.length + q.2.length = g.1.length + g.2.length := by
  induction H generalizing g with
  | nil => rfl
  | cons x l ih =>
    have a := trace_count x g.1 (Nat.le_refl _)
    simp only [List.foldl_cons]
    rw [ih];simp only [visitRoot,List.length_append,moves_length];omega

theorem collect_roots (H : List V) (g : Store V) :
    (H.foldl visitRoot g).2=g.2++(collect H g.1).flatten := by
  induction H generalizing g with
  | nil => simp [collect]
  | cons x l ih =>
    rw [List.foldl_cons,ih];simp only [visitRoot,collect,List.flatten_cons,List.append_assoc]

variable [Codec V]
def storeCost (e k : Nat) := ((e+1)*k+1)+((e+1)*k+1)+1
theorem store_limit (H : List V) (g : Graph V) {l : Graph V} (full : ∀ e, e ∈ l) :
    Bit.width (H.foldl visitRoot (g,[])) ≤ storeCost (Bit.width l) (Bit.width g) := by
  let u := H.foldl visitRoot (g,[])
  have c : u.1.length+u.2.length = g.length+0 := count_roots H (g,[])
  have lim (a : Graph V) (h : a.length≤g.length) :
      Bit.width a ≤ (Bit.width l+1)*Bit.width g+1 :=
    Nat.le_trans (width_list (l:=a) (fun x _ => width_mem (full x)))
      (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_trans h (Nat.le_of_succ_le (width_length g)))) (Nat.le_refl _))
  change Bit.width (u.1,u.2) ≤ _
  rw [width_pair,storeCost]
  exact Nat.add_le_add (Nat.add_le_add (lim _ (by omega)) (lim _ (by omega))) (Nat.le_refl _)

end

variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {l vs : ∀ i, List (V i)} {a : ∀ i, V i}
    {g b : ∀ i, Graph (V i)} {d : ∀ i, Space (V i)} {p : ∀ i, V i → Rat} {Q : I → Rat}

theorem traceProgram (pool : Pool n s vs) (x : Calc n s a) (h : Calc n s g) :
    Calc n s (fun i =>
      ((trace (g i).length (a i) (g i)).left,(trace (g i).length (a i) (g i)).way)) := by
  have raw := h.asDisplay.num
  have len : Unary n s (fun i => 2*(g i).length+1) :=
    (Unary.times (u:=fun _ => 2) (h.code.const [(),()]) raw).plus
      (v:=fun _ => 1) (h.code.const [()])
  have z := (((pool.bound.plus (Bounded.const n 1)).times (len.bound.plus
    (Bounded.const n 1))).plus (Bounded.const n 1))
  have cost := (z.plus ((h.bound.plus z).plus (Bounded.const n 1))).plus (Bounded.const n 1)
  have initial := x.singleton.pair (h.pair
    (show Calc n s (fun i => ([] : List (V i))) from PT.const h.input .tip))
  have result : Calc n s (fun i => repeatN Bit.tourStep ([a i],g i,[]) (2*(g i).length+1)) :=
    len.loop initial cost (fun i _ lim => euler_size (pool.full i) (g i) (a i) lim)
      (fun _ _ _ _ old => old.tourStep)
  exact (result.snd.fst.pair result.snd.snd.rest).same
    (fun i => by rw [leftover,depth_result];rfl)

theorem collectProgram (pool : Pool n s vs) (root : Calc n s l) (h : Calc n s g) :
    Calc n s (fun i => (collect (l i) (g i)).flatten) := by
  let F := fun i (t : List (V i)) => t.foldl visitRoot (g i,[])
  have init : Calc n s (fun i => F i []) :=
    h.pair (show Calc n s (fun i => ([] : Graph (V i))) from PT.const h.input .tip)
  have cap := (((pool.graph.bound.plus (Bounded.const n 1)).times h.bound).plus (Bounded.const n 1))
  have result : Calc n s (fun i => F i (l i)) := by
    apply root.scan F init
    · exact (((cap.plus cap).plus (Bounded.const n 1)).reindex Visit.i).le
        (fun j => store_limit j.prev (g j.i) (pool.graph.full j.i))
    · intro z point old ctx
      have u := traceProgram (pool.pull Visit.i ctx) point old.fst
      exact (u.fst.pair (old.snd.append (moves point u.snd))).same (fun j => by
        simp only [F,List.foldl_append,List.foldl_cons,List.foldl_nil];rfl)
  exact result.snd.same (fun i => collect_roots (l i) (g i,[]))

theorem useTwo (pool : Pool n s vs) (metric : Apply n s (fun i => Network.fare (d i)))
    (scores : Apply n s p) (x : Calc n s a) (q : Ready n s Q)
    (base : Calc n s g) (other : Calc n s b) :
    Calc n s (fun i => Quota.useTwo (vs i) (d i) (p i) (a i) (Q i) (g i) (b i)) := by
  have extraP : Calc n s (fun i => extra (g i) (b i)) := by
    apply other.filter (fun i e => decide (e ∉ g i))
    intro z e ctx
    exact (e.member (base.pull Visit.i ctx)).not.same (fun _ => by simp)
  have circ := collectProgram pool (x.cons (vertices base)) (extraP.append extraP)
  exact interpolate pool metric scores x q (base.append base) circ

end Offline2087.Program
