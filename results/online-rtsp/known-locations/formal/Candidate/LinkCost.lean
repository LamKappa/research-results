import Candidate.ProjectedCharge
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}

variable {x o : V} {l : List V}

omit [DecidableEq V] in
theorem mapped_length (d : Space V) (f : V → V) (x : V) (l : List V) :
    length d (f x) (l.map f)=sumOn (moves x l) (fun e => d.d (f e.1) (f e.2)) := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons,next_length,ih]
    rfl

def linkPrice (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (a : Ball V) :=
  treeCost d (contacts d pool se s t o a) (center d se t o a)

def linkSum (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V) (o : V) :=
  sumOn (labelList se t) (linkPrice d pool se s t o)

theorem link_route (e : Pairing d pool se s t o) (nd : pool.Nodup)
    (hit : a ∈ labelList se t) (full : pool ⊆ x::l) (part : x::l ⊆ pool) :
    linkPrice d pool se s t o a ≤ sumOn (moves x l) (fun p => stepFee d se s t o p.1 p.2 a) := by
  let f := retract d se s t o a
  let u := contacts d pool se s t o a
  have no : u.Nodup := (nd.filter _).filter _
  have q : u ⊆ f x::l.map f := by
    intro y m
    have h := full (cell_iff.mp (contact_iff.mp m).1).1
    exact List.mem_map.mpr ⟨y,h,retract_fixed m⟩
  have p : f x::l.map f ⊆ u := by
    intro y m
    have mm : y ∈ (x::l).map f := m
    obtain ⟨z,k,rfl⟩ := List.mem_map.mp mm
    exact e.retracts hit (part k)
  have z := tree_open d no (e.center hit) q p
  rw [mapped_length] at z
  exact z

theorem bound_links (e : Pairing d pool se s t o) (nd : pool.Nodup)
    (full : pool ⊆ x::l) (part : x::l ⊆ pool) :
    linkSum d pool se s t o ≤ fee d pool se (moves x l) (s,t) := by
  have loc := moves_local (part (.head _)) (xs:=l) (fun _ t => part (.tail _ t))
  exact Rat.le_trans (sumOn_mono _ (fun _ h => link_route e nd h full part)) (e.charges loc)

def edgePlan (d : Space V) (pool : List V) (o : V) :=
  moves o (twice pool o (fare d))

def choosePair (d : Space V) (pool : List V) (o : V) (J : Nat) :=
  winner d pool (seeds d pool (sparseFactor J)) (edgePlan d pool o) J

structure Geometry (d : Space V) (pool : List V) (o : V)
    (se : List (Ball V)) (s t : Stage V) (K : Rat) : Prop where
  nd : pool.Nodup
  assembly : Pairing d pool se s t o
  sparse : Light d (backbone d pool se t o) K
  displacement : ∀ x ∈ pool, ∀ y ∈ pool, sameCell d se t x y=false →
    d.d x (project d se s o x) ≤ 2/(ratio-1)*d.d x y
  diameter : ∀ x l, pool ⊆ x::l → x::l ⊆ pool →
    diamSum d pool se t ≤ tiny*length d x l
  link : ∀ x l, pool ⊆ x::l → x::l ⊆ pool →
    linkSum d pool se s t o ≤ tau*length d x l

theorem tree_of_walk {r : V} (nd : pool.Nodup) (home : r ∈ pool)
    (full : pool ⊆ x::l) (part : x::l ⊆ pool) :
    treeCost d pool r ≤ length d x l := tree_open d nd home full part

theorem prepare (d : Space V) (nd : pool.Nodup) (root : o ∈ pool)
    (J : Nat) (enough : 77*epochs ≤ J) :
    let q := choosePair d pool o J
    Geometry d pool o (seeds d pool (sparseFactor J)) q.1 q.2 (2*sparseFactor J) := by
  let se := seeds d pool (sparseFactor J)
  have init := basis_seed d pool (sparseFactor J)
  let H := twice pool o (fare d)
  have ⟨ok,_,pay⟩ := double_actual nd root (w:=fare d) d.symm
  have full : pool ⊆ o::H := fun i => ok.includes i
  have part : o::H ⊆ pool := by
    intro i m;rcases List.mem_cons.mp m with rfl|h
    · exact root
    · exact ok.inside _ h
  have loc : Local pool (edgePlan d pool o) := moves_local root (fun _ m => ok.inside _ m)
  let q := choosePair d pool o J
  obtain ⟨fine,coarse,after,apart,big,late⟩ := select_info d init loc (J:=J)
    (by have e : 1 ≤ epochs := (by decide +kernel);omega)
  have joint : Pairing d pool se q.1 q.2 o := ⟨init,root,fine,coarse,after⟩
  have sparse := coarse.ok.backbone_sparse init coarse.separate big coarse.birth o
  refine ⟨nd,joint,skeleton_light d nd (fun _ m => (back_iff.mp m).1) sparse,
    fun _ p _ _ h => separated_distance init fine.ok fine.separate coarse.separate
      after p root h ratio_gt apart,?_,?_⟩
  · intro x l m u
    have radius := packing d pool (sparseFactor J) nd x l m u
    have pos : 0 ≤ length d x l := nn_sum (fun _ _ => d.pos ..)
    apply Rat.le_trans (coarse.ok.width_bound init)
    exact tiny_width _ _ _ J (Rat.le_trans radius (by grind)) late init.mass_pos pos
  · intro x l m u
    have pos : 0 ≤ length d x l := nn_sum (fun _ _ => d.pos ..)
    have price := tree_of_walk (d:=d) nd root m u
    change sumOn (edgePlan d pool o) (fare d) = 2*treeCost d pool o at pay
    apply Rat.le_trans (bound_links joint nd full part)
    exact calibration _ _ _ (price_total d init loc enough) (by grind) pos

theorem chosen_geometry (d : Space V) (nd : pool.Nodup) (root : o ∈ pool) :
    let q := choosePair d pool o layers
    Geometry d pool o (seeds d pool (sparseFactor layers)) q.1 q.2 (2*sparseFactor layers) :=
  prepare d nd root layers (by decide +kernel)

end OnlineRTSP.Geo
