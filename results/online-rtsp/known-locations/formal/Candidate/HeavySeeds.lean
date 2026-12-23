import Candidate.SeedPacking
namespace OnlineRTSP.Geo
open Network

variable {V : Type} [DecidableEq V] (d : Space V) (pool : List V) (L : Rat)

def heavy (b : Ball V) :=
  0 < b.2 ∧ L*b.2 < treeCost d (region d b pool) b.1

def heavyTest (b : Ball V) :=
  decide (0 < b.2) && decide (L*b.2 < treeCost d (region d b pool) b.1)

def allBalls (d : Space V) (pool : List V) :=
  pool.flatMap fun x => (Network.complete pool).map (fun e => (x,fare d e))

def choices := (allBalls d pool).filter (heavyTest d pool L)
def seeds := picked d (choices d pool L)

theorem choice_iff (b : Ball V) :
    b ∈ choices d pool L ↔ b.1 ∈ pool ∧ (∃ x ∈ pool, ∃ y ∈ pool, d.d x y=b.2) ∧
      heavy d pool L b := by
  simp only [choices,List.mem_filter,allBalls,List.mem_flatMap,List.mem_map,in_complete,
    Within,heavyTest,Bool.and_eq_true,decide_eq_true_eq,heavy]
  constructor
  · rintro ⟨⟨u,m,e,⟨p,q⟩,rfl⟩,b⟩
    exact ⟨m,⟨e.1,p,e.2,q,rfl⟩,b⟩
  · rintro ⟨u,⟨x,m,y,n,t⟩,k⟩
    exact ⟨⟨b.1,u,(x,y),⟨m,n⟩,Prod.ext rfl t⟩,k⟩

theorem seed_spec :
    spread d (seeds d pool L) ∧
    (∀ b ∈ seeds d pool L, b.1 ∈ pool ∧ heavy d pool L b) ∧
    (∀ b ∈ choices d pool L, ∃ a ∈ seeds d pool L, blocks d a b) := by
  have pos : ∀ b ∈ choices d pool L, 0<b.2 :=
    fun b h => ((choice_iff d pool L b).mp h).2.2.1
  have h := greedy_pack d (choices d pool L) pos _ (Nat.le_refl _)
  refine ⟨h.2.1,?_,h.2.2⟩
  intro b m
  have t := (choice_iff d pool L b).mp (h.1 m)
  exact ⟨t.1,t.2.2⟩

def mass (l : List (Ball V)) := sumOn l Prod.snd

theorem packing (nd : pool.Nodup) (x : V) (l : List V)
    (all : pool ⊆ x::l) (sub : x::l ⊆ pool) :
    L*mass (seeds d pool L) ≤ 2*length d x l := by
  obtain ⟨sep,paid,_⟩ := seed_spec d pool L
  let s := seeds d pool L
  have c : ∀ b ∈ s, L*b.2 ≤ 2*sumOn (moves x l) (credit d b) := by
    intro b m
    obtain ⟨root,pos,big⟩ := paid b m
    exact Rat.le_trans (Rat.le_of_lt big) (region_cost d b pool nd x l root (Rat.le_of_lt pos) all sub)
  have h := sumOn_mono s c
  rw [sum_left,sum_left] at h
  have := all_charges d sep x l
  exact Rat.le_trans h (by unfold s;grind)

theorem packing_twice (nd : pool.Nodup) (x : V) (root : x ∈ pool) (l : List V)
    (full : pool ⊆ x::l) (part : x::l ⊆ pool) :
    L*mass (seeds d pool L) ≤ 4*length d x l := by
  have m := tree_open d nd root full part
  have ⟨ok,_,pay⟩ := double_actual nd root (w:=fare d) d.symm
  have a := packing d pool L nd x (twice pool x (fare d)) (fun _ e => ok.includes _ e)
    (by intro i h;rcases List.mem_cons.mp h with rfl|e;exact root;exact ok.inside i e)
  change length d x (twice pool x (fare d))=2*treeCost d pool x at pay
  grind

theorem dominated (u : V) (m : u ∈ pool) (r : Rat)
    (x y : V) (hx : x ∈ pool) (hy : y ∈ pool) (w : d.d x y=r)
    (pos : 0<r) (big : L*r < treeCost d (region d (u,r) pool) u) :
    ∃ b ∈ seeds d pool L, r ≤ b.2 ∧
      ∀ v, d.d u v ≤ r → d.d b.1 v ≤ 5*b.2 := by
  have p := (choice_iff d pool L (u,r)).mpr ⟨m,⟨x,hx,y,hy,w⟩,pos,big⟩
  obtain ⟨a,hit,ge,h⟩ := (seed_spec d pool L).2.2 _ p
  dsimp only at h ge
  refine ⟨a,hit,ge,fun v e => ?_⟩
  have := d.tri a.1 u v;grind

end OnlineRTSP.Geo
