import Candidate.CutPrice

namespace OnlineRTSP.Price
open Network Join
variable {V : Type} [DecidableEq V] {pool vs : List V}

def indicator (l : Graph V) : Edge V → Rat := fun i => if i ∈ l then 1 else 0

theorem support_total {l t : Graph V} (nd : l.Nodup) (clean : t.Nodup)
    (sub : l ⊆ t) (f : Edge V → Rat) :
    sumOn t (fun i => if i ∈ l then f i else 0) = sumOn l f := by
  have p := use_bits clean nd sub
  have eq := (sum_mask t _ f).symm.trans (sum_perm p f)
  apply Eq.trans _ eq
  apply sumOn_congr
  intro i _
  simp [chooseOn]

theorem walk_capacity {path : List V} {r : V} (nd : vs.Nodup) (order : (r::path).Perm vs) :
    CutPoint vs (complete vs) (indicator (moves r (path++[r]))) ∧
    ∀ d : Space V, pay (complete vs) (indicator (moves r (path++[r]))) (fare d)=via d r r path := by
  obtain ⟨clean,cap⟩ := cycle_relaxation order nd
  let edges := moves r (path++[r])
  have subset : edges ⊆ complete vs := fun i h => in_complete.mpr (cap.on i h)
  have cost := support_total clean (simple_edges nd) subset
  refine ⟨⟨fun _ h => in_complete.mp h,fun _ _ => by unfold indicator;grind,?_⟩,?_⟩
  · intro c a b
    have total : boundary (complete vs) (indicator edges) c = boundary edges (fun _ => 1) c := by
      apply Eq.trans _ (cost (fun i => edgeCut c i 1))
      apply sumOn_congr
      intro i _
      unfold indicator edgeCut;grind
    rw [show boundary _ _ _ = _ from total]
    exact cap.large c a b
  · intro d
    apply Eq.trans _ (cost (fare d))
    apply sumOn_congr
    intro i _
    unfold indicator;split <;> grind

theorem price_le (all : ∀ v, v ∈ pool) (d : Space V) (nd : vs.Nodup)
    {path : List V} {r : V} (order : (r::path).Perm vs) :
    mu pool vs d ≤ via d r r path := by
  obtain ⟨cap,h⟩ := walk_capacity nd order
  rw [←h d]
  exact (price_exact all nd d).2 _ cap

theorem below_walk (all : ∀ v, v ∈ pool) (d : Space V) (nd : vs.Nodup)
    {l : List V} {r : V} (start : r ∈ vs) (closed : endpoint r l=r) (cover : vs ⊆ r::l) :
    mu pool vs d ≤ length d r l := by
  have sub : vs.erase r ⊆ l := fun i m => (List.mem_cons.mp
    (cover (List.mem_of_mem_erase m))).resolve_left (gone nd start i m)
  obtain ⟨q,c⟩ := record_route d r r (nd.erase _) sub closed
  have p := (q.cons r).trans (List.perm_cons_erase start).symm
  exact Rat.le_trans (price_le all d nd p) c

theorem nonnegative (all : ∀ v, v ∈ pool) (nd : vs.Nodup) (d : Space V) :
    0 ≤ mu pool vs d := by
  obtain ⟨y,c,_,e⟩ := (price_exact all nd d).1
  rw [←e]
  exact nn_sum (fun i m => Rat.mul_nonneg (c.nonneg i m) (d.pos ..))

theorem prices_for_tour (all : ∀ v, v ∈ pool) (full : pool.Nodup) (nd : vs.Nodup)
    {r : V} (home : r ∈ vs) (d : Space V) :
    let order := Stored.travel pool vs r d
    order.Perm (vs.erase r) ∧ mu pool vs d ≤ via d r r order ∧
    via d r r order ≤ 3/2*mu pool vs d ∧
    sumOn (Stored.smallTree pool vs [r] r (fare d)) (fare d) ≤ mu pool vs d := by
  obtain ⟨y,c,_,e⟩ := (price_exact all nd d).1
  obtain ⟨order,_,_,lp⟩ := Stored.tour_correct pool all full home nd d
  intro path
  refine ⟨order,price_le all d nd ((order.cons _).trans (List.perm_cons_erase home).symm),?_,?_⟩
  · rw [←e];exact lp _ _ (simple_edges nd) c
  · rw [Stored.tree_eq pool all,←e]
    exact tree_from_lp c (.head _) (by simpa) nd (fun _ _ => d.pos ..)

theorem prices_for_repair (all : ∀ v, v ∈ pool) (full : pool.Nodup) (nd : vs.Nodup)
    {r : V} (home : r ∈ vs) (d : Space V) {g : Graph V} (loc : Local vs g) :
    let edges := Stored.pairs pool vs r d g
    Pairing g edges ∧ sumOn edges (fare d) ≤ mu pool vs d/2 := by
  obtain ⟨y,c,_,e⟩ := (price_exact all nd d).1
  obtain ⟨M,ok,cheap⟩ := pairing_le_half d all full (simple_edges nd) c home loc
  rw [Stored.pairs_eq pool all,←e]
  have p := minimum_pairs d r all full nd loc
  exact ⟨p.1,Rat.le_trans (p.2 _ ok) cheap⟩

end OnlineRTSP.Price
