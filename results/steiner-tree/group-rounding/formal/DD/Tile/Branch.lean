import DD.Tile.Rise
import DD.Tile.Call

namespace DD.Tile.Signal
open Kind Term Page
noncomputable section

structure Twin (a : Job) (b : Geo) : Prop extends Measured a b where
  dual : ¬a.unary
  close : a.dual → a.split → 6*(b.w-b.W) ≤ b.x ∧ 6*(b.W-b.w) ≤ b.x ∧ 6*b.g ≤ b.x
  away : a.dual → ¬a.split → b.x ≤ 6*(b.w-b.W) ∨ b.x ≤ 6*(b.W-b.w) ∨ b.x ≤ 6*b.g
  turn : ¬a.split → if a.way == 0 then a.pivot b ≤ 0 else 0 ≤ a.pivot b
  tag : a.handler a.way → if a.special then a.tgt b ≤ 2*Job.clip b else 2*Job.clip b ≤ a.tgt b

namespace State
variable {s : ℕ → ℝ} {b : Geo} {a : Job} {f : Bool}
variable (h : State a b f s)
include h

theorem gate_eval : eval s (gate a) = a.pivot b := by
  simp only [gate,Job.pivot,eval_ite,ev_add,ev_sub,ev_scale,h.toRead.ew,h.toRead.eW,
      h.toRead.eg,h.uE,h.vE]
  push_cast; rfl

theorem ways_live (m : Twin a b) : (ways a).Live s := by
  rw [ways,join_live,put_live,put_live]
  constructor
  · intro d
    split
    · rename_i k;obtain ⟨e,v,w⟩ := m.close d k
      simp only [facts_live,List.forall_mem_cons,List.not_mem_nil,false_implies,ev_sub,
        ev_scale,h.xE,h.toRead.ew,h.toRead.eW,h.toRead.eg]
      push_cast
      exact ⟨sub_nonneg.mpr e,sub_nonneg.mpr v,sub_nonneg.mpr w,fun _ => True.intro⟩
    · rename_i k
      rw [three_simple]
      simp only [ev_sub,ev_scale,h.toRead.eg,h.toRead.ew,h.toRead.eW,h.xE]
      push_cast;simpa only [sub_nonneg] using m.away d k
  · intro d
    have z := m.turn (by simpa using d)
    rw [facts_live]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,eval_ite,ev_neg,h.gate_eval]
    split at z <;> rename_i k
    · rw [ite_eq_left k]; exact ⟨neg_nonneg.mpr z,fun _ => True.intro⟩
    · rw [ite_eq_right k]; exact ⟨z,fun _ => True.intro⟩

theorem arm_live (m : Twin a b) (rgt : Bool) :
    (childPages a rgt).Live s := by
  rw [childPages,put_live]
  intro _
  obtain ⟨ht,hr,hd⟩ := h.toRead.leg rgt
  obtain ⟨n,t,p⟩ := h.toRead.pressure_bound m.toMeasured.toLegal rgt
  have shape : (side rgt).Stamped s (mheight b rgt) (length b rgt) 0 := by
    cases rgt
    · exact h.i m.dual
    · exact h.j m.dual
  refine pulse (Job.Label.well a rgt) shape n t p ht hr hd ?_ ?_
  · cases rgt
    · exact h.d43 m.dual
    · exact h.d45 m.dual
  · cases rgt
    · exact h.d44 m.dual
    · exact h.d46 m.dual

theorem arm_eval (dual : ¬a.unary) (right : Bool) :
    eval s (childCost a right) = a.armValue b right := by
  obtain ⟨ht,hr,_⟩ := h.toRead.leg right
  have cm' : (cm:ℝ) = Price.m := change_units.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have cC' : (cC:ℝ) = Price.cherry := change_units.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ac : eval s (act right) =
      (a.badge right).net (mheight b right) (length b right) (reach b right) := by
    cases right
    · exact h.d44 dual
    · exact h.d46 dual
  rw [childCost,eval_ite,cherryP,ev_add,ev_scale,ev_scale,ev_add,ev_sub,ht,hr,cm',cC',ac]
  cases right <;> rfl

theorem def_eval (dual : ¬a.unary) : eval s (deficit a) = a.lowCharge b := by
  simp only [deficit,Job.lowCharge,ev_sub,ev_scale,ev_add,eval_ite,h.toRead.eg,h.zE,
    h.toRead.er,h.qE,h.vE,h.d24 dual,ev_zero]
  push_cast
  split_ifs <;> ring

theorem low_live (m : Twin a b) : (lowParts a).Live s := by
  rw [lowParts,put_live];intro _
  have x := m.toMeasured.toLegal
  rw [join_live,put_live,join_live,small_live,pos_live,pos_live,h.def_eval m.dual]
  constructor
  · intro _
    rw [h.d23 m.dual,h.d24 m.dual,ev_scale,h.uE,h.toRead.eg,ev_sub,ev_scale,h.uE,h.toRead.eg]
    have g0 := x.g0
    have u0 := m.u0
    push_cast; rw [one_div,inv_mul_eq_div]
    exact ⟨⟨rfl,le_min g0 (by linarith)⟩,rfl,max_le u0 (by linarith)⟩
  · rw [h.d25 m.dual,h.zE]
    have h1 := m.toMeasured.q_bounds.1
    have h2 : 0 ≤ max 0 (b.u/2-b.g) := le_max_left ..
    refine ⟨rfl,max_le m.z0 ?_⟩
    unfold Job.lowCharge
    split_ifs <;> linarith [x.r0,x.g0,m.v0]

end State
end
end DD.Tile.Signal
