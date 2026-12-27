import Candidate.Offline2087.Checkpoints
import Candidate.Offline2087.UndoCode

namespace Offline2087.Split
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit
open Distribution

section
variable {V : Type}
def display (vs : List V) (s : NetworkState V) :=
  (Stored.save vs s.1,Stored.save (Network.complete vs) s.2)
def boundHistory (m k g u r c : Nat) := ((m+r+1+1)*k+1)+((g+c+1+1)*u+1)+1

variable [DecidableEq V] [Codec V] {vs : List V} {o : V} {r : V → Rat} {z : Cap V} {D : Nat}
theorem hist_size (a : Valid vs o z r) (v : lattice D z) (w : ∀ x, IntegralAt D (r x))
    (d : 0<D) (l : List V) :
    Bit.width (display vs (history vs o r z l)) ≤
      boundHistory (Bit.width vs) vs.length (Bit.width (Network.complete vs))
        (Network.complete vs).length (Bit.width (vs.map r)+Bit.width (0:Rat)) (loadSize D (total vs z)) := by
  let S := history vs o r z l
  obtain ⟨b,k,_,rate,cap⟩ := forward a v w l
  have hi (x : V) : Bit.width (S.1 x) ≤ Bit.width (vs.map r)+Bit.width (0:Rat) := by
    have p : S.1 x=r x ∨ S.1 x=0 := rate x
    rcases p with t|t
    · rw [t];exact Nat.le_trans (width_mem (List.mem_map.mpr ⟨x,a.full x,rfl⟩))
        (Nat.le_add_right ..)
    · rw [t];exact Nat.le_add_left ..
  have h₀ (x) (m : x ∈ Stored.save vs S.1) :
      Bit.width x ≤ Bit.width vs + (Bit.width (vs.map r)+Bit.width (0:Rat))+1 := by
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp m
    rw [width_pair];exact Nat.add_le_add (Nat.add_le_add (width_mem mem) (hi _)) (Nat.le_refl _)
  have h₁ (x) (m : x ∈ Stored.save (Network.complete vs) S.2) :
      Bit.width x ≤ Bit.width (Network.complete vs)+loadSize D (total vs z)+1 := by
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp m
    rw [width_pair]
    exact Nat.add_le_add (Nat.add_le_add (width_mem mem) (paid_width d (k _) (b.nn _)
      (Rat.le_trans (total_bound b.nn b.full _) cap))) (Nat.le_refl _)
  have x := width_list h₀
  have y := width_list h₁
  rw [Stored.save_length] at x y
  rw [display,width_pair]
  exact Nat.add_le_add (Nat.add_le_add x y) (Nat.le_refl _)
end

variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {vs nodes : ∀ i, List (V i)} {z : ∀ i, Cap (V i)}
    {p o : ∀ i, V i} {r : ∀ i, V i → Rat} {D : I → Nat}

theorem rate_code (rates : Apply n s r) (a : Calc n s p) :
    Apply n s (fun i => absentRate (p i) (r i)) := by
  intro J y k u ctx t
  have eq := t.eq (a.pull k ctx)
  exact (eq.ite (ctx.const 0) (rates k u ctx t).use).calc.same
    (fun _ => by simp only [absentRate,decide_eq_true_eq])

theorem forward_code (pool : Pool n s vs) (origin : Calc n s o)
    (cap : Apply n s z) (rates : Apply n s r) (list : Calc n s nodes)
    (valid : ∀ i, Valid (vs i) (o i) (z i) (r i))
    (positive : ∀ i, 0<D i) (dp : Bounded n (fun i => digits (D i)))
    (amounts : ∀ i, lattice (D i) (z i)) (prices : ∀ i a, IntegralAt (D i) (r i a)) :
    Calc n s (fun i => display (vs i) (history (vs i) (o i) (r i) (z i) (nodes i))) := by
  let F := fun i l => display (vs i) (history (vs i) (o i) (r i) (z i) l)
  have charge : Ready n s (fun i => total (vs i) (z i)) := pool.graph.data.sumOn cap
  have cost := bounded_money dp charge
  have rSize := (pool.data.vector rates).bound.plus (Bounded.const n (Bit.width (0:Rat)))
  have z₀ := (((pool.bound.plus rSize).plus (Bounded.const n 1)).plus (Bounded.const n 1))
  have z₁ := (((pool.graph.bound.plus cost).plus (Bounded.const n 1)).plus (Bounded.const n 1))
  have room := (((z₀.times pool.unary.bound).plus (Bounded.const n 1)).plus
    ((z₁.times pool.graph.unary.bound).plus (Bounded.const n 1))).plus (Bounded.const n 1)
  have start := (pool.data.save rates).pair (pool.graph.data.save cap)
  apply list.scan F start
  · exact (room.reindex Visit.i).le (fun k => hist_size (valid _) (amounts _) (prices _)
      (positive _) k.prev)
  · intro y x last ctx
    let state := fun j : Visit nodes => history (vs j.i) (o j.i) (r j.i) (z j.i) j.prev
    have g := pool.pull Visit.i ctx
    have h := g.lookup (f:=fun j => (state j).1) last.fst (ctx.const (0:Rat)).calc
    have c := g.graph.lookup (f:=fun j => (state j).2) last.snd (ctx.const (0:Rat)).calc
    have d := rate_code h x
    have p := fun j : Visit nodes => forward (valid j.i) (amounts _) (prices _) j.prev
    have out := record_program g (origin.pull Visit.i ctx) c d x
      (fun j => free (p j).1 j.a) (fun j => positive j.i) (dp.reindex Visit.i)
      (fun j => (p j).2.1) (fun j => rate_integral (p j).2.2.1 _)
    exact ((g.data.save d).pair out.fst).same (fun j => by
      simp only [F,state,history,List.foldl_append,List.foldl_cons,List.foldl_nil,display,chargeOff,
        recordCode,report_spec];rfl)

end Offline2087.Split
