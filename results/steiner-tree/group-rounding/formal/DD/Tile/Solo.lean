import DD.Tile.Rise
/-! The real hypotheses for the direct-leaf rows. For an equally long
sibling, the weaker debit is required even if the leaf is not used as the
nearest representative. -/
namespace DD.Tile.Signal
open Kind Term Page
noncomputable section

structure Solo (a : Job) (b : Geo) (f : Bool) : Prop extends Measured a b where
  mono : a.unary
  leaf : b.u = 0
  ratio : 3*b.y ≤ 10*b.x
  broad : a.wide → 5*b.x ≤ 8*b.W
  mid : a.mid → 2*b.x ≤ 5*b.W ∧ 8*b.W ≤ 5*b.x
  spare : a.spare → 5*b.W ≤ 2*b.x
  shut : a.shut → b.g = 0 ∧ (a.j = C → b.x ≤ 10*b.W)
  credit : a.third → ¬f → b.g = 0
  narrow : a.j = N → a.ty = N → (Job.loEdge a.way:ℝ)*b.v ≤ b.z ∧
    (a.way ≠ 3 → b.z ≤ (Job.loEdge (a.way+1):ℝ)*b.v)

variable {s : ℕ → ℝ} {b : Geo} {a : Job} {f : Bool}
theorem pressure_nn (b : Geo) : 0 ≤ b.pressure := by
  have hv : b.vStar ≤ b.uStar := max_le_max le_rfl (by
    linarith [min_le_left b.k (max b.u b.v)])
  exact add_nonneg (mul_nonneg (Price.early.1.trans Price.early.2.1).le (le_max_left ..))
    (mul_nonneg Price.early.1.le (sub_nonneg.mpr hv))

namespace Solo
variable (m : Solo a b f)
include m
theorem K : b.k = b.v-b.excess :=
  (m.toMeasured.toLegal.single m.leaf).1.trans Geo.Legal.v_cut.symm
theorem V : b.vStar = b.uStar := by
  have k : b.k ≤ max b.u b.v := (m.toMeasured.toLegal.single m.leaf).1.trans_le
    ((min_le_right ..).trans (le_max_right ..))
  rw [Geo.vStar,min_eq_left k];rfl

omit m in
theorem refund : -(23/4000)*b.r ≤ a.thirdFee b f := by
  have h : 0 ≤ a.imp b := by unfold Job.imp;split;exact pressure_nn b;exact le_rfl
  unfold Job.thirdFee;split
  · linarith [min_le_left (b.r/2) b.uStar]
  · linarith
end Solo

namespace State
variable (h : State a b f s) (m : Solo a b f)
include h m

theorem refundRows (ht : a.third) :
    (small 22 ((1/2:ℚ) • r) A ++ facts [atom 43+(23/4000:ℚ) • r] ++
      either [one (atom 43 - give a),(-g,atom 43 - take a)]).Live s := by
  have rn := m.toMeasured.toLegal.r0
  have pu : 0 ≤ b.uStar := le_max_left ..
  rw [join_live,join_live,small_live,facts_live,two_live]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [h.v22,ev_scale,h.toRead.er,h.toRead.eA]
    exact ⟨by push_cast;rw [one_div,inv_mul_eq_div],le_min (by linarith) pu⟩
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,ev_add,h.m43 m.mono,ev_scale,
      h.toRead.er]
    exact ⟨by push_cast;linarith [Solo.refund (a:=a) (b:=b) (f:=f)],fun _ => True.intro⟩
  · simp only [one,ev_neg,ev_sub,h.toRead.eg,h.m43 m.mono,h.leftFee,ev_zero]
    by_cases d : f
    · left
      constructor
      · rw [give,ev_add,ev_scale,ev_scale,h.v22,h.degree,Job.thirdFee,ite_eq_left d]
        push_cast;linarith
      · exact le_rfl
    · right
      rw [Job.thirdFee,ite_eq_right d,m.credit ht d]
      exact ⟨by simp,sub_nonneg.mpr le_rfl⟩

theorem orientation : (unaryRows a).Live s := by
  simp only [unaryRows,join_live,both_live,put_live,ev_sub,h.toRead.ev0,h.toRead.eA,
    h.uE,h.kE,h.VE,h.oE]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨m.leaf,sub_eq_zero.mpr m.K⟩,sub_eq_zero.mpr m.V⟩,
    (m.toMeasured.toLegal.single m.leaf).2⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,by simpa only [join_live] using h.refundRows m⟩
  · simp [h.xE,h.yE];linarith [m.ratio]
  · intro t;simp [h.toRead.eW,h.xE];linarith [m.broad t]
  · intro t;simp [h.toRead.eW,h.xE];constructor <;> linarith [m.mid t]
  · intro t;simp [h.toRead.eW,h.xE];linarith [m.spare t]
  · intro t
    obtain ⟨hg,hc⟩ := m.shut t
    simp only [facts_live,List.forall_mem_cons,List.not_mem_nil,false_implies,ev_neg,
      h.toRead.eg,hg,ev_sub,ev_scale,h.toRead.eW,h.xE]
    refine ⟨⟨by simp,fun _ => True.intro⟩,fun q => ⟨?_,fun _ => True.intro⟩⟩
    push_cast;linarith [hc (by simpa using q)]
end State
end
end DD.Tile.Signal
