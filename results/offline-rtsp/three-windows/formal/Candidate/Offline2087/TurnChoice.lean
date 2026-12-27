import Candidate.Offline2087.ExpectedRoll
namespace Offline2087.Roll
open OnlineRTSP OnlineRTSP.Network Quota Color Channel Circle Island
variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {r : Roll C V} {t : Cell} {i : C} {x : V} {e : Edge V}
    {g : Paint C V} {claim : V → C} {l : C → List V}

def options (r : Roll C V) :=
  r.cells.flatMap fun t => ((r.caseOf t).solve r.limit r.budget).toList.map (Prod.mk t)
def select (r : Roll C V) := r.options.headD ((0,0),[])

omit [DecidableEq C] [DecidableEq V] in
theorem budget_pos (r : Roll C V) : 0<r.budget := Nat.succ_pos _
theorem options_iff {g : Graph V} :
    (t,g) ∈ r.options ↔ t∈r.cells ∧ (r.caseOf t).solve r.limit r.budget=some g := by
  simp only [options,List.mem_flatMap,List.mem_map,Prod.mk.injEq,Option.mem_toList]
  grind

theorem Long.some_phase (h : r.Long) (p : r.Compared g claim) :
    ∃ x, x ∈ r.options := by
  obtain ⟨l,q⟩ := h.toBase.trace p
  let cost := fun t => sumOn r.b.axis.labels
      (fun i => sumOn (Paint.closed r.home (r.travel l i)) ((r.caseOf t).fee i))
  obtain ⟨t,m,c⟩ := (law h).exists_under cost
  have cap : cost t≤r.limit := Rat.le_trans c (h.average q)
  have a := (h.recovery t).implement (T:=r.limit) (tours h.toBase p q t) cap
  obtain ⟨w,k,_⟩ := (h.recovery t).complete r.budget_pos ⟨_,a⟩
  exact ⟨(t,w),options_iff.mpr ⟨m,k⟩⟩

theorem Long.returned (h : r.Long) (p : r.Compared g claim) :
    r.select.1 ∈ r.cells ∧ (r.caseOf r.select.1).Good r.limit r.select.2 := by
  have a : r.select ∈ r.options := by
    obtain ⟨w,m⟩ := h.some_phase p
    unfold select;generalize r.options=l at m ⊢
    cases l with
    | nil => contradiction
    | cons x l => exact .head _
  obtain ⟨q,c⟩ := (options_iff (r:=r) (t:=r.select.1) (g:=r.select.2)).mp a
  have x := (h.recovery r.select.1).solve (T:=r.limit) r.budget_pos
  rw [c] at x;exact ⟨q,x⟩

theorem Long.ride (h : r.Long) (m : t∈r.cells) (i : C) :
    Paint.bill r.b.axis r.b.d (r.stages t) i ≤
      (r.b.axis.labels.length:Rat)*(2*r.b.D)+(r.h-r.delay i)+r.extra := by
  have u := Orbit.rides_bill h.good.dia h.orbit.pos (h.line t) r.b.anchor h.good.axis i
    h.time (h.clocks m)
  have a : max 0 (r.s+r.h-max r.s (r.b.axis.left i))=r.h-r.delay i := by
    have := (h.delay i).2;have := h.pos;unfold Roll.delay at *;grind
  rw [a] at u
  have d := (h.delay i).1
  have k := Rat.mul_le_mul_of_nonneg_left d (show 0≤r.ρ-1 by have := h.ge;grind)
  have b := h.charged;have c := h.price
  exact Rat.le_trans u (by grind)
end Offline2087.Roll
