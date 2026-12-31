import DD.Tile.Begin
namespace DD.Tile.Signal
open Kind Page Term

variable {s : ℕ → ℝ} {b : Geo} {a : Job} {f : Bool}

theorem small_live {i : ℕ} {x y : Term} :
    (small i x y).Live s ↔ eval s (atom i) = min (x.eval s) (y.eval s) ∧
    0 ≤ eval s (atom i) := by simp [small]

theorem pos_live {i : ℕ} {x y : Term} :
    (pos i x y).Live s ↔ eval s (atom i) = max 0 (x.eval s) ∧
    eval s (atom i) ≤ y.eval s := by simp [pos]

theorem eval_ite {p : Prop} [Decidable p] {x y : Term} :
    (if p then x else y).eval s = if p then x.eval s else y.eval s := by split <;> rfl

namespace State
variable (h : State a b f s) (m : Measured a b)
include h m

theorem restricted : (narrow a).Live s := by
  obtain ⟨lo,lr,hi⟩ := m.edge_bounds
  have rx : b.r ≤ b.x := sub_le_self _ m.z0
  have lr' := lr.trans rx
  have hl : b.uStar ≤ b.x := max_le m.toLegal.x0 ((sub_le_self _ m.z0).trans (Geo.Legal.kx b))
  have hv : b.vStar ≤ b.uStar := max_le_max le_rfl (by
    linarith [min_le_left b.k (max b.u b.v)])
  have hn : max 0 (min b.x b.v-b.z) ≤ b.x :=
    max_le m.toLegal.x0 ((sub_le_self _ m.z0).trans (min_le_left ..))
  simp only [narrow,join_live,put_live,pos_live,small_live,h.entries.1,h.entries.2.1,
    ev_sub,h.toRead.ev0,h.toRead.eA,h.VE,h.vE,h.xE,h.zE,h.uE,
    h.v11,h.v12,h.v13,h.v14,h.v15,h.v16,h.v17,h.v18,h.v19,h.v20,h.v21,Geo.Legal.v_cut]
  refine ⟨⟨fun _ => ⟨True.intro,le_min m.z0 m.v0⟩,fun _ => ⟨True.intro,le_min m.z0 m.u0⟩⟩,fun _ => ?_⟩
  have uu : 0 ≤ b.uStar := le_max_left ..
  have xx := m.toLegal.x0
  have tail (c d : ℝ) (nn : 0 ≤ d) : max 0 (min (a.low b) c - d) ≤ b.x :=
    max_le xx ((sub_le_self _ nn).trans ((min_le_left ..).trans lr'))
  refine ⟨⟨⟨⟨⟨True.intro,max_le xx ((sub_le_self _ uu).trans lr')⟩,
    ⟨True.intro,max_le xx ((sub_le_self _ hi).trans (hv.trans hl))⟩⟩,
    fun _ => ⟨True.intro,max_le m.u0 (sub_le_self _ m.z0)⟩⟩,?_⟩,?_⟩
  · exact fun _ => ⟨⟨⟨True.intro,max_le m.v0 (sub_le_self _ m.z0)⟩,
      ⟨True.intro,le_min lo (le_max_left ..)⟩⟩,⟨True.intro,tail _ _ (le_max_left ..)⟩⟩
  · exact fun _ => ⟨⟨⟨True.intro,hn⟩,⟨True.intro,le_min lo (le_max_left ..)⟩⟩,⟨True.intro,tail _ _ (le_max_left ..)⟩⟩

theorem common_live : (stem a).Live s := by
  simp only [stem,join_live]
  exact ⟨⟨⟨h.toRead.base m.toLegal,h.bound m⟩,h.restricted m⟩,h.first_live⟩

theorem opening (hu : a.unary → b.u = 0) :
    eval s (before a.toRole) =
    b.bare - (if a.unary then 0 else Price.turn*b.g) +
    (a.j.level+a.ty.level-a.i.upper:ℚ)*b.g + a.i.level*b.u + a.j.level*b.v -
    a.ty.level*b.z + a.factor*b.pressure := by
  have cB' : (cB:ℝ) = Price.B := change_units.2.2.2.2.1
  have cl : (cL:ℝ) = Price.L := change_units.2.2.1
  have tau : (ct:ℝ) = Price.tau := change_units.2.2.2.1
  have ee : (cE:ℝ) = Price.E := change_units.2.2.2.2.2.1
  have z : ((23/18-cB:ℚ):ℝ) = 23/18-Price.B := by push_cast;rw [cB']
  have t : ((40/1000:ℚ):ℝ) = Price.turn := by norm_num [Price.turn]
  rw [m.toLegal.opening]
  by_cases u : a.unary
  · obtain ⟨q,j⟩ := m.toLegal.single (hu u)
    simp only [before,u,ite_true,ev_add,ev_sub,ev_zero,ev_scale,h.toRead.eg,h.toRead.ePress,
      h.dE,h.zE,h.exE,h.uE,h.vE,z,cl,tau,q,j,hu u,Geo.Legal.v_cut]
    ring
  · simp only [before,ite_eq_right u,ev_add,ev_sub,ev_scale,h.toRead.eg,h.toRead.ePress,
      h.toRead.ev0,h.dE,h.zE,h.exE,h.uE,h.vE,h.oE,h.kE,z,cl,tau,ee,t]
    ring

theorem basic_value (hu : a.unary → b.u = 0) :
    eval s (basic a) = a.common b := by
  have ee : (cE:ℝ) = Price.E := change_units.2.2.2.2.2.1
  rw [basic,Job.common,ev_add,ev_sub,h.opening m hu,h.first_price]
  congr 1
  by_cases u : a.hi
  · simp only [u,ite_true,ev_add,ev_scale,eval_ite,h.v16,h.v17,h.v20,h.v21,ev_zero,ee]
    norm_num
  · simp [u]

end State
end DD.Tile.Signal
