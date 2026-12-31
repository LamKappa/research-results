import DD.Tile.Solo
import DD.Tile.Deviation
namespace DD.Tile.Signal
open Term Page Kind
noncomputable section

variable {a : Job} {b : Geo} {s : ℕ → ℝ} {f : Bool}

namespace State
variable (h : State a b f s) (m : Solo a b f)
include h m
theorem go_value : eval s (go a) = a.cashed b := by
  rw [go,Job.cashed]
  split
  · exact h.m24 m.mono
  · exact h.m23 m.mono

theorem stop_value : eval s (stop a) = a.second b := by
  rw [stop,Job.second]
  split
  · exact h.m24 m.mono
  · exact h.m23 m.mono

omit m in
theorem fine_value : eval s (lowFine a) = a.power b := by
  simp only [lowFine,Job.power,ev_add,ev_scale,ev_sub,h.zE,h.qE,h.vE,h.toRead.eg,
    eval_ite,ev_zero]
  split <;> push_cast <;> ring

theorem go_live : (unaryAngles a).Live s := by
  have leg := m.toMeasured.toLegal
  have z0 := m.z0
  have x0 := leg.x0
  have c1 : 0 ≤ max 0 (b.x-b.W) := le_max_left ..
  have c2 : max 0 (b.x-b.W) ≤ b.x := max_le x0 (sub_le_self _ leg.W0)
  have gh : 0 ≤ a.cashed b := by
    rw [Job.cashed];split
    · exact c1.trans (le_max_left ..)
    · exact c1
  have y0 := leg.y0
  have q0 := m.toMeasured.q_bounds.1
  have qh := m.toMeasured.q_bounds.2
  have b1 : max 0 (b.g-2*b.z+b.q) ≤ b.y :=
    max_le y0 (by unfold Geo.g;unfold Geo.t at qh; linarith)
  have b2 : max 0 (a.power b) ≤ 3*b.y := by
    apply max_le (by linarith)
    have r := m.zx.trans m.xy
    have gg := leg.g0
    have g1 : b.g ≤ b.y := sub_le_self _ x0
    rw [Job.power];split <;> linarith [m.vy]
  simp only [unaryAngles,join_live,put_live,pos_live,small_live,cap_live,h.go_value m,
    h.fine_value,ev_sub,ev_add,ev_scale,h.toRead.ev0,Geo.Legal.v_cut,h.toRead.eW,
    h.toRead.er,h.toRead.eg,h.xE,h.yE,h.zE,h.qE,h.m23 m.mono,h.m24 m.mono,
    h.m25 m.mono,h.m26 m.mono,h.m27 m.mono,h.m28 m.mono]
  push_cast
  have nr : 0 ≤ 13/20*b.r := mul_nonneg (by norm_num) leg.r0
  refine ⟨⟨⟨⟨fun _ => ⟨?_,fun _ => ?_⟩,fun _ => ?_⟩,?_⟩,?_⟩,fun _ => ?_⟩ <;>
    simp [c2,nr,gh,b1,b2,Job.halt,x0]

theorem sub_live : (subRows a).Live s := by
  have sk := h.sub m.mono
  have stamp : (next a).Stamped s (eval s y) (eval s v)
      (eval s (if a.j == Z then g else 0)) := by
    rw [h.yE,h.vE,eval_ite,h.toRead.eg,ev_zero];exact sk
  rw [subRows,put_live];intro _
  rw [join_live,join_live,put_live,put_live]
  refine ⟨⟨stamp.live,?_⟩,?_⟩
  · intro q
    have z : a.j = Z := by simpa using q
    obtain ⟨_,lo,hi⟩ := m.band m.mono z
    rw [facts_live]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,ev_sub,ev_scale,
      h.toRead.eg,h.yE,Job.subpanel,ite_eq_left q]
    exact ⟨sub_nonneg.mpr lo,sub_nonneg.mpr hi,fun _ => True.intro⟩
  · intro q
    simp only [Bool.and_eq_true,beq_iff_eq] at q
    obtain ⟨lo,hi⟩ := m.narrow q.1 q.2
    simp only [join_live,put_live,facts_live,List.forall_mem_cons,List.not_mem_nil,false_implies,
      ev_sub,ev_scale,h.vE,h.zE,bne_iff_ne]
    exact ⟨⟨sub_nonneg.mpr lo,fun _ => True.intro⟩,
      fun n => ⟨sub_nonneg.mpr (hi n),fun _ => True.intro⟩⟩

theorem sub_value :
    eval s (if a.j == C then cherryP y v else (next a).fare a.child) = a.innerPrice b := by
  rw [Job.innerPrice]
  split
  · have cm' : (cm:ℝ) = Price.m := change_units.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have cC' : (cC:ℝ) = Price.cherry := change_units.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [cherryP,ev_add,ev_scale,ev_scale,ev_sub,ev_add,h.yE,h.vE,cm',cC']
  · exact (h.sub m.mono).quote _
end State
end
end DD.Tile.Signal
