import Candidate.RequestMenu
import Candidate.TakePair
namespace OnlineRTSP.Bit
open Stack Network Advance Deterministic
variable {I J : Type} {N : I→Nat} {s : I→Expr} {V : I→Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {m : ∀ i, Dock (V i)} {r : ∀ i, V i→Rat} {L : Nat}
    {v w : ∀ i, V i} {B C time : I→Rat} {actor : I→Action} {g : Enclose.Book}

theorem seen_finite {A : Type} [Codec A] [Faithful A] [DecidableEq A] {x : I→A}
    (h : Ready N s x) {l : List A} (hit : ∀ i,x i∈l) :
    Listed N s x := by
  refine ⟨⟨_,hit⟩,?_⟩
  intro f
  have a := h.const (l.filter f)
  exact (h.calc.member a.calc).same (fun i => by apply Bool.eq_iff_iff.mpr;simp [hit])

theorem ReadDock.seen (h : ReadDock N s m r L) (a : Calc N s v) :
    Ready N s (fun i => (m i).seenAt (v i)) := by
  let f := fun (i : I) (k : Index) => decide (k.val<(m i).requests.menu.ask) &&
    decide (0<(m i).launch.remain k) && decide ((m i).chair k=v i)
  have u (k : Index) : Ready N s (fun i => f i k) :=
    ((h.requests.test (fun t => decide (k.val<t.menu.ask))).and
      ((h.time.const 0).ratLt (h.launch_prices.2 k))).and ((h.chair k).eq a)
  have fixed := listed_const a.input ()
  exact (fixed.foldCases (l:=universe4) f u).read (fun q => q.1.map Fin.val)

theorem ReadDock.order (h : ReadDock N s m r L) :
    Listed N s (fun i => (m i).order) := by
  have plan : Calc N s (fun i => (m i).order) := by
    apply h.front.flatMap
    intro z v ctx; exact ((h.pull Visit.i ctx).seen v).calc
  apply seen_finite plan.use (l:=(List.range 4).flatMap scenarios)
  intro i
  obtain ⟨C,g⟩ := h.valid i
  exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr
    (show (m i).requests.menu.ask<4 by have := g.authorized;omega),
    reachable_covered g.toStarts.attend⟩

end OnlineRTSP.Bit

