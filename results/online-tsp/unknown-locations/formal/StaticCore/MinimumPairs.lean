import StaticCore.PathPair
import StaticCore.RestoreJoin
namespace OnlineRTSP.Network
open Join

variable {V : Type} [DecidableEq V] {pool vs : List V} {g a : Graph V}

omit [DecidableEq V] in
theorem simple_edges (nd : vs.Nodup) : (complete vs).Nodup := by
  apply nodup_flat nd
  · intro i
    exact nodup_map_injective nd _ (fun _ _ e => (Prod.mk.inj e).2)
  · intro i j e x y
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp x
    obtain ⟨t,_,eq⟩ := List.mem_map.mp y
    exact (Prod.mk.inj eq).1.symm

omit [DecidableEq V] in
theorem incidence_simple (nd : (incidence g).Nodup) : g.Nodup := by
  induction g with
  | nil => exact List.nodup_nil
  | cons e g ih =>
    change (e.1::e.2::incidence g).Nodup at nd
    obtain ⟨a,t⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨fun m => a (.tail _ (endpoint_entry m).1),?_⟩
    exact ih (List.nodup_cons.mp t).2

theorem flip_together (full : ∀ i, i ∈ pool) (nd : pool.Nodup)
    (eq : ∀ i, odd i a=odd i g) (c : Mask V) : flips c a=flips c g := by
  let rep := fun l : Graph V => (⟨id,incidence l⟩ : Instance V (Edge V))
  have hl (l : Graph V) : flips c l=toggle (Cut.selected pool (rep l)) c :=
    (parity_of_incidence c l).symm.trans (Cut.xor_labels full nd (rep l) c).symm
  have q (l : Graph V) (i : V) : oddVertex (rep l) i=odd i l :=
    (parity_of_incidence _ l).trans (odd_at l i)
  have e : oddVertex (rep a)=oddVertex (rep g) :=
    funext fun i => (q _ i).trans ((eq i).trans (q _ i).symm)
  rw [hl a,hl g,Cut.selected,Cut.selected,e]

theorem matching_is_join (full : ∀ i, i ∈ pool) (nd : pool.Nodup) (r : V)
    (ok : Pairing g a) : Repair (repairing g r r) a := by
  intro c
  rw [odd_side]
  have eq := flip_together full nd (pairing_parity ok) c
  change flips c a=_
  rw [eq];simp

theorem join_has_pair {r : V} (ok : Repair (repairing g r r) a) :
    ∀ i, odd i a=odd i g := by
  intro i
  have t := ok (point i)
  change flips (point i) a = _ at t
  rw [odd_at,odd_side,odd_at] at t
  simpa using t

def paritySolver (pool vs : List V) (r : V) (d : Space V) (g : Graph V) :=
  let l := complete vs
  cheapestJoin (Flow.detect pool) (repairing g r r) l (Flow.scaled l (fare d))

def minimumPairs (pool vs : List V) (r : V) (d : Space V) (g : Graph V) :=
  compress (paritySolver pool vs r d g)

omit [DecidableEq V] in
theorem scaled_cost {d : Space V} {u l : Graph V} (subset : u ⊆ l) :
    (totalBits (Flow.scaled l (fare d)) u:Rat) =
      (Flow.common (fare d) l:Rat) * sumOn u (fare d) := by
  rw [←Join.cost_count,←sum_left]
  apply sumOn_congr
  intro i m
  exact Flow.integral_capacity (f:=fare d) (fun _ _ => d.pos ..) i (subset m)

theorem minimum_pairs (d : Space V) (r : V) (full : ∀ i, i ∈ pool) (nd : pool.Nodup)
    (distinct : vs.Nodup) (locality : Local vs g) :
    MinPairs d g (minimumPairs pool vs r d g) := by
  let l := complete vs
  let w := Flow.scaled l (fare d)
  let a := paritySolver pool vs r d g
  have valid {b} (m : Pairing g b) : b ⊆ l := fun e h =>
    in_complete.mpr (pair_local m locality e h)
  obtain ⟨match0,pr,_⟩ := match_from_edges d g
  have best : Least (repairing g r r) l w a :=
    get_cheapest full nd (Flow.detects full nd) (simple_edges distinct) (incidence_simple pr.1)
      (valid pr) (matching_is_join full nd r pr)
  have eq := join_has_pair best.valid
  have ⟨q,price⟩ := pairs_out d (g:=a) (Nat.le_refl _)
  refine ⟨⟨q.1,?_⟩,?_⟩
  · intro i
    change i ∈ incidence (pairOff a.length a) ↔ _
    rw [q.2,eq]
  · intro b u
    have cmp := best.minimal b (incidence_simple u.1) (valid u) (matching_is_join full nd r u)
    have h := Rat.natCast_le_natCast.mpr cmp
    unfold w at h
    rw [scaled_cost best.original,scaled_cost (valid u)] at h
    exact Rat.le_trans price (Rat.le_of_mul_le_mul_left h
      (Rat.natCast_pos.mpr (Flow.common_positive _ _)))

def christofides (pool vs : List V) (r : V) (d : Space V) :=
  chOrder vs r d (minimumPairs pool vs r d (spanning vs r (fare d)))

theorem static_route (d : Space V) {r : V} (root : r ∈ vs) (nd : vs.Nodup)
    (full : ∀ i, i ∈ pool) (clean : pool.Nodup) :
    let route := christofides pool vs r d
    route.Perm (vs.erase r) ∧
    via d r r route ≤ 2*sumOn (spanning vs r (fare d)) (fare d) ∧
    (∀ path, (r::path).Perm vs → via d r r route ≤ 3/2*via d r r path) ∧
    ∀ l x, l.Nodup → CutPoint vs l x → via d r r route ≤ 3/2*pay l x (fare d) := by
  have optimal := minimum_pairs d r full clean nd (spanning_valid nd root (fare d)).1
  have b := same_output d root nd full clean optimal
  exact ⟨(ch_shortcut d root nd optimal.1).1,b.1,b.2,fun _ _ u c =>
    (ch_lp d root nd full clean optimal u c).2⟩

end OnlineRTSP.Network
