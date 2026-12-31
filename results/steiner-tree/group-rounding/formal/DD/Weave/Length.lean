import DD.Weave.Signed
import DD.Weave.Unary
import DD.Weave.Clip
/-! The true stem is never truncated in the forest. On the clipped
comparison row we leave explicit funds for every error charged per unit
of the long part. -/
namespace DD.Weave
open Early KSum Twig Price Tile Tile.Kind Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι} {ξ L w : ℝ}
  {c : Site V} {n : Note} {t : BTree V}

theorem clipping (y x d : ℝ) (pos : 0 ≤ d) :
    min x (max 0 (y+d)) ≤ min x (max 0 y)+d := by
  rw [←min_add_add_right,←max_add_add_right]
  exact min_le_min (le_add_of_nonneg_right pos) (max_le_max (by linarith) le_rfl)

theorem extra_slice (h : c.OK A) :
    c.w-c.z = over c.left c.w ∧ excess c.tree.near c.w = over c.left c.w / 2 := by
  have e := (short_length c.tree c.w).1
  rw [h.sort] at e
  exact ⟨by unfold Site.z;linarith,by rw [h.sort];rfl⟩

theorem unit_gain (h : c.OK A) (p : InBand ξ) :
    (1/20+1/10/2+2*Price.turn'+e₃+1/1000)*over c.left c.w ≤ spine A ξ c := by
  have m := high_le h.part (show Inner c.tree from trivial) p
  exact mul_le_mul_of_nonneg_right (by linarith [Tile.new_slack]) (over0 ..)

theorem drops (h : c.OK A) (s : Legal A ξ c.tree c.w L n) :
    let v := n.angle*Late.near c.tree c.w
    0 ≤ v-shortAngle c n ∧ v-shortAngle c n ≤ over c.left c.w := by
  intro v
  have z : v-shortAngle c n = n.angle * over c.left c.w := by
    rw [←(extra_slice h).1]
    unfold v shortAngle Late.near;rw [h.sort];ring
  rw [z]
  exact ⟨mul_nonneg s.fraction.1 (over0 ..),
    mul_le_of_le_one_left (over0 ..) (by linarith [s.fraction.2])⟩

omit [DecidableEq V] in
theorem cash_high {k : Kind} (t : BTree V) (n : Note) (w L : ℝ) :
    0 ≤ bulkLoss k n t w L ∧ bulkLoss k n t w L ≤ Price.turn'*max 0 (L-Late.near t w) := by
  have x := le_max_left (0:ℝ) (L-Late.near t w)
  rw [bulkLoss];split
  · exact ⟨mul_nonneg (by rw [chargeAt];split <;> norm_num [Price.turn',Price.turn]) x,
    mul_le_mul_of_nonneg_right (by rw [chargeAt];split <;> norm_num [Price.turn',Price.turn]) x⟩
  · exact ⟨le_rfl,mul_nonneg (by norm_num [Price.turn']) x⟩

theorem carrier_visits (h : A.Region t) (p : InBand ξ) (n : Note) :
    chargeAt (tag A ξ t) n ≤ Late.slope (A.rate t) := by
  rw [chargeAt];split
  · rename_i u
    have e : tag A ξ t = Z := by
      have eq := (Bool.and_eq_true ..).mp u
      exact beq_iff_eq.mp eq.1
    have z : A.slice t < ξ := lt_of_not_ge fun f => child_below h (Finset.Subset.refl _) f e
    exact le_of_eq (ite_eq_left (low_case p z).1.le).symm
  · exact (Late.slope_floor _).1

theorem long_root (h : c.OK A) (s : Legal A ξ c.tree c.w L n)
    (j : Job) (layout : Layout j) (ty : j.ty = tag A ξ c.tree) (choice : j.slot = n.state)
    (x : Geo) (x1 : x.t = c.left+c.z) (r : x.r = c.rho) (q : x.q = shortAngle c n) :
    facePrice (tag A ξ c.tree) n c.tree c.w ≤ j.rootPrice x + over c.left c.w / 20 := by
  let a := token (tag A ξ c.tree) n
  have k : j.key = a.key := by rw [Role.key,ty,choice];rfl
  have d : j.panel = a.panel := by simp [Role.panel,Role.digit,Role.banded,Role.lo,a,token,ty,choice]
  have h1 : tag A ξ c.tree ≠ T := tag_inner _ _ (show Inner c.tree from trivial)
  have h2 : tag A ξ c.tree ≠ C := by
    rw [←ty];rcases layout.parent with h|h <;> rw [h] <;> simp
  rw [facePrice]
  simp only [beq_iff_eq,h1,h2,ite_false]
  have hh := s.within
  have upper := long_saving (k:=a.key) (j:=a.panel) (w:=c.w)
    (k ▸ layout.row_limit) h.x0 hh.2.2.1 hh.2.2.2
  rw [Job.rootPrice,x1,r,q,k,d,shortAngle,slack,remain,Late.near,h.sort]
  exact upper
end
end DD.Weave
