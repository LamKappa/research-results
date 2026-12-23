import Streaming
namespace UnknownLocations.Observed
open Cost Reverse
open OnlineRTSP (Machine Poly)

def StaticAch (ρ : Rat) := 1 ≤ ρ ∧ StaticRate ρ

-- This outer relaxation drops every unneeded constraint on movements.
-- It is used only for a lower bound, never to infer online efficiency.
def Outer (β : Rat) :=
  1 ≤ β ∧ ∃ z : Behavior, Priority z β ∧ Feed z.log

-- An inner family, deliberately narrow, with the concrete event machine,
-- true timed execution and total bit bound of the forward construction.
def Inner (β : Rat) :=
  ∃ (ρ : Rat) (f : Solver) (vm : Machine) (q : Poly),
    β = 1+ρ ∧ 1 ≤ ρ ∧ Plain ρ f ∧ Standalone f ∧
    (∀ a, Calendar a → Certified vm q ρ f a) ∧
    Priority (batches ρ f) β ∧ Feed (batches ρ f).log

variable {β ρ η : Rat} {z : Behavior}

theorem inner_outer (h : Inner β) : Outer β := by
  obtain ⟨ρ,f,_,_,eq,pos,_,_,_,p,t⟩ := h
  exact ⟨by grind,batches ρ f,p,t⟩

theorem forward (h : StaticAch ρ) : Inner (1+ρ) := by
  obtain ⟨p,f,ok,pt⟩ := h
  obtain ⟨vm,q,all⟩ := general_transfer p ok pt
  exact ⟨ρ,f,vm,q,rfl,p,ok,pt,all,batch_priority p ok,batch_feed p ok pt⟩

theorem choose_k (β η : Rat) (pos : 0 < η) :
    ∃ k : Nat, 0 < k ∧ β+4 ≤ (k:Rat)*η := by
  let q := (β+4)/η
  refine ⟨q.num.natAbs+1,by omega,?_⟩
  have b := OnlineRTSP.le_num_size q
  have c := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt pos)
  have e : q*η=β+4 := Rat.div_mul_cancel (by grind)
  rw [Rat.natCast_add];grind

theorem reverse (p : Priority z β) (fe : Feed z.log) (hb : 1 ≤ β) (pos : 0 < η) :
    ∃ k, 0 < k ∧ Plain (β-1+η) (solveStatic k z.log) ∧ Standalone (solveStatic k z.log) := by
  obtain ⟨k,hk,slack⟩ := choose_k β η pos
  exact ⟨k,hk,reverse_fixed (forget p) (feed_replay fe) hb hk slack⟩

-- Rates are encoded by their rational lower bounds. Equality of these
-- downward cuts is equality of infima, including irrational endpoints.
def Lower (P : Rat → Prop) (t : Rat) := ∀ r, P r → t ≤ r

def oneStop : Job := ⟨1,0,[1]⟩

theorem unit_metric : SiteMetric [oneStop] := by
  have e : dist depot oneStop = 1 := by simp [dist,oneStop,depot]
  have e' := (symm oneStop depot).trans e
  refine ⟨?_,?_,?_⟩
  · simp [Separated,e]
  · intro x hx y hy
    simp at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      simp only [e,e',self_dist] <;> grind
  · intro x hx y hy u hu
    simp at hx hy hu
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hu with rfl|rfl <;>
      simp only [e,e',self_dist] <;> grind

theorem unit_rate {f : Solver} (h : Plain ρ f) : 1 ≤ ρ := by
  obtain ⟨p,b⟩ := h _ unit_metric
  have e : dist depot oneStop = 1 := by simp [dist,oneStop,depot]
  have e' := (symm oneStop depot).trans e
  have v := b _ (.refl _)
  rw [p.eq_singleton] at v
  simp only [walk,e,e'] at v
  grind

theorem shifted_infimum (P : Rat → Prop)
    (lower : ∀ β, P β → Outer β) (upper : ∀ β, Inner β → P β) (x : Rat) :
    Lower P (x+1) ↔ Lower StaticAch x := by
  constructor
  · intro h a ha
    have := h _ (upper _ (forward ha));grind
  · intro h b hb
    obtain ⟨pos,z,pri,fe⟩ := lower _ hb
    have close (e : Rat) (he : 0 < e) : x ≤ b-1+e := by
      obtain ⟨k,_,u⟩ := reverse pri fe pos he
      exact h _ ⟨unit_rate u.1,solveStatic k z.log,u⟩
    by_cases hle : x+1 ≤ b
    · exact hle
    · have := close ((x+1-b)/2) (by grind)
      grind

theorem inner_inf (x : Rat) : Lower Inner (x+1) ↔ Lower StaticAch x :=
  shifted_infimum Inner (fun _ => inner_outer) (fun _ h => h) x

theorem outer_inf (x : Rat) : Lower Outer (x+1) ↔ Lower StaticAch x :=
  shifted_infimum Outer (fun _ h => h) (fun _ => inner_outer) x

theorem inhabited : StaticAch (3/2) ∧ Inner (5/2) := by
  have h : StaticAch (3/2) := ⟨by grind,Static.solve,Static.plain,unwrapped baseline_program⟩
  exact ⟨h,by rw [show (5/2:Rat)=1+3/2 by grind]; exact forward h⟩

#print axioms forward
#print axioms reverse
#print axioms shifted_infimum
#print axioms inhabited
end UnknownLocations.Observed
