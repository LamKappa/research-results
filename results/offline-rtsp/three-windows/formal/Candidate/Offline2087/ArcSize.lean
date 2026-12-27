import Candidate.Offline2087.Exhaust
import Candidate.Offline2087.Quanta
namespace Offline2087.Split
open OnlineRTSP OnlineRTSP.Network
variable {V : Type} {vs : List V} {o p : V} {z : Cap V} {r : V → Rat}
    {D : Nat} {S : Quota.Side V}

def total (vs : List V) (z : Cap V) := sumOn (Network.complete vs) z
def lattice (D : Nat) (z : Cap V) := ∀ e, IntegralAt D (z e)

theorem total_bound (h : ∀ e, 0≤z e) (full : ∀ v, v ∈ vs) (e) : z e ≤ total vs z :=
  Payment.member_le (fun e _ => h e) (in_complete.mpr ⟨full _,full _⟩)

theorem cut_grid (a : lattice D z) (S : Quota.Side V) :
    IntegralAt D (cut vs z S) := by
  apply IntegralAt.sum;intro e _
  unfold emit;split
  · exact a e
  · exact IntegralAt.zero _

variable [DecidableEq V]
theorem delta_grid (a : lattice D z) (k : ∀ v, IntegralAt D (r v)) (e : Edge V) :
    IntegralAt D (delta vs o r p z e) := by
  unfold delta;split
  · exact IntegralAt.zero _
  · let g := z (p,e.2)::costs vs o p e.1 e.2 z r
    have h := cheapest_mem id (z (e.1,p)) g
    rcases List.mem_cons.mp h with u|u
    · rw [u];exact a _
    rcases List.mem_cons.mp u with y|y
    · rw [y];exact a _
    obtain ⟨q,m,v⟩ := List.mem_map.mp y
    change IntegralAt D (cheapest id _ g)
    rw [←v]
    exact (cut_grid a _).sub (k _)

theorem patch_grid (a : lattice D z) {x : Rat} (t : IntegralAt D x) (p : V) (e : Edge V) :
    lattice D (patch z p e x) := by
  have w (q : Edge V) {v} (h : IntegralAt D v) (u) : IntegralAt D (changeAt q v u) := by
    unfold changeAt;split
    · exact h
    · exact IntegralAt.zero _
  intro i
  exact (((a i).add (w _ t _)).add (w _ t.neg _)).add (w _ t.neg _)

theorem step_grid (a : lattice D z) (k : ∀ v, IntegralAt D (r v))
    (vs : List V) (o p : V) (e : Edge V) :
    lattice D (step vs o r p z e) := patch_grid a (delta_grid a k e) _ _

theorem total_falls (h : Valid vs o z r) (p : V) (e : Edge V) (x : Rat) :
    total vs (patch z p e x) = total vs z-x := by
  have u := pay_delta h (fun _ => 1) p e x
  simp only [pay,Rat.mul_one] at u
  unfold total;grind

theorem scan_state (h : Valid vs o z r) (a : lattice D z) (k : ∀ v, IntegralAt D (r v))
    (p : V) (l : Graph V) :
    lattice D (scan vs o r p z l) ∧ total vs (scan vs o r p z l) ≤ total vs z := by
  induction l generalizing z with
  | nil => exact ⟨a,Rat.le_refl⟩
  | cons e l ih =>
    have v := safe h p e
    obtain ⟨d,x⟩ := ih (v.preserve h) (step_grid a k vs o p e)
    have y : total vs (step vs o r p z e) ≤ total vs z := by
      rw [step,total_falls h];have := v.nn;grind
    exact ⟨d,Rat.le_trans x y⟩

structure Record (V : Type) where
  before : Cap V
  data : List (Edge V × Rat)
def recordStep (vs : List V) (o : V) (r : V → Rat) (p : V) (l : Record V) (e : Edge V) :=
  let q := delta vs o r p l.before e
  Record.mk (patch l.before p e q) ((e,q)::l.data)
def report (vs : List V) (o : V) (r : V → Rat) (p : V) (z : Cap V) (l : Graph V) :=
  l.foldl (recordStep vs o r p) ⟨z,[]⟩
def edits (vs : List V) (o : V) (r : V → Rat) (p : V) (z : Cap V) : Graph V → List (Edge V × Rat)
  | [] => []
  | e::l => edits vs o r p (step vs o r p z e) l ++ [(e,delta vs o r p z e)]

theorem printed (vs : List V) (o : V) (r : V → Rat) (p : V) (z : Cap V) (l : Graph V)
    (q : List (Edge V × Rat)) :
    l.foldl (recordStep vs o r p) ⟨z,q⟩ =
      ⟨scan vs o r p z l,edits vs o r p z l++q⟩ := by
  induction l generalizing z q with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldl_cons,recordStep]
    dsimp only
    rw [ih,edits,List.append_assoc,List.singleton_append]
    rfl

theorem report_spec (vs : List V) (o : V) (r : V → Rat) (p : V) (z : Cap V) (l : Graph V) :
    report vs o r p z l = ⟨scan vs o r p z l,edits vs o r p z l⟩ := by
  rw [report,printed,List.append_nil]

theorem edit_size (vs : List V) (o : V) (r : V → Rat) (p : V) (z : Cap V) (l : Graph V) :
    (edits vs o r p z l).length=l.length := by
  induction l generalizing z with
  | nil => rfl
  | cons e l ih => rw [edits,List.length_append,ih];rfl

theorem edit_width (h : Valid vs o z r) (a : lattice D z) (k : ∀ v, IntegralAt D (r v))
    (p : V) (l : Graph V) : ∀ t ∈ edits vs o r p z l,
      IntegralAt D t.2 ∧ 0 ≤ t.2 ∧ t.2 ≤ total vs z := by
  induction l generalizing z with
  | nil => simp [edits]
  | cons e l ih =>
    have v := safe h p e
    rw [edits]
    intro t m
    rcases List.mem_append.mp m with q|q
    · have A := ih (v.preserve h) (step_grid a k vs o p e) t q
      have y : total vs (step vs o r p z e) ≤ total vs z := by
        rw [step,total_falls h];have := v.nn;grind
      exact ⟨A.1,A.2.1,Rat.le_trans A.2.2 y⟩
    · obtain rfl := List.mem_singleton.mp q
      exact ⟨delta_grid a k e,v.nn,Rat.le_trans v.first (total_bound h.nn h.full _)⟩
end Offline2087.Split
