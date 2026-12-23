import Candidate.Discount
namespace OnlineRTSP.Branch
open Network
variable {V : Type} {vs roots late targets rest u : List V} {g h k : Graph V}
    {x y z o : V} {e : Edge V} {w : Edge V → Rat}

variable [DecidableEq V] {q : Rat}


theorem incoming (miss : ∀ x ∈ u, x ∉ roots) (m : x ∈ u) (seen : Found g roots x) :
    ∃ e ∈ g, entering u e=true := by
  apply Classical.byContradiction
  intro no
  have u0 : Starts roots (fun i => decide (i ∉ u)) :=
    fun i a => decide_eq_true (fun k => miss i k a)
  have c : Closed g (fun i => decide (i ∉ u)) := by
    intro e hit a
    exact decide_eq_true (fun v => no ⟨e,hit,enters.mpr ⟨of_decide_eq_true a,v⟩⟩)
  exact of_decide_eq_true (seen _ u0 c) m

theorem Opened.charge (h : Opened vs roots u w q) (b : Delivers g roots vs) :
    sumOn g (deduct w u q)+q ≤ sumOn g w := by
  obtain ⟨z,m⟩ := h.src.hits
  obtain ⟨e,t,a⟩ := incoming h.src.fresh m (b _ (h.src.inside m))
  have low (l : Graph V) : sumOn l (deduct w u q) ≤ sumOn l w := by
    apply sumOn_mono
    intro x _;have := h.pos;unfold deduct;split <;> grind
  clear b
  induction g with
  | nil => contradiction
  | cons d g ih =>
    change deduct w u q d+sumOn g (deduct w u q)+q ≤ w d+sumOn g w
    rcases List.mem_cons.mp t with rfl|v
    · rw [deduct,ite_eq_left a];have := low g;grind
    · have z := ih v
      have step : deduct w u q d ≤ w d := by have := h.pos;unfold deduct;split <;> grind
      grind

def untouched (u : List V) (g : Graph V) := g.filter (fun e => !(entering u e))

theorem untouched_iff : e ∈ untouched u g ↔ e ∈ g ∧ entering u e=false := by simp [untouched]

theorem unaltered (w : Edge V → Rat) (u : List V) (q : Rat) (g : Graph V) :
    sumOn (untouched u g) w = sumOn (untouched u g) (deduct w u q) := by
  apply sumOn_congr
  intro e m;rw [deduct,(untouched_iff.mp m).2];rfl

omit [DecidableEq V] in
theorem subgraph_cost (cost : Nonnegative vs w) (loc : Local vs g) (sub : h.Sublist g) :
    sumOn h w ≤ sumOn g w := by
  induction sub with
  | slnil => exact Rat.le_refl
  | cons i _ ih =>
    have m := cost i (loc _ (.head _))
    have q := ih (fun _ v => loc _ (.tail _ v))
    exact Rat.le_trans q (by rw [show ∀ l, sumOn (i::l) w=w i+sumOn l w from fun _ => rfl];grind)
  | cons_cons i _ ih =>
    exact Rat.add_le_add_left.mpr (ih (fun _ v => loc _ (.tail _ v)))

theorem one_incoming (cost : Nonnegative vs w) (loc : Local vs g) (m : e ∈ g)
    (a : entering u e=true) :
    w e+sumOn (untouched u g) w ≤ sumOn g w := by
  induction g with
  | nil => contradiction
  | cons i g ih =>
    have incl : Local vs g := fun _ v => loc _ (.tail _ v)
    have fee := cost i (loc _ (.head _))
    change w e+sumOn (untouched u (i::g)) w ≤ w i+sumOn g w
    unfold untouched;rw [List.filter_cons]
    rcases List.mem_cons.mp m with eq|v
    · subst i;rw [a]
      exact Rat.add_le_add_left.mpr (subgraph_cost cost incl (List.filter_sublist ..))
    · have q := ih incl v
      change w e+sumOn (g.filter _) w ≤ _ at q
      split
      · rename_i cond
        change w e+(w i+sumOn (g.filter _) w) ≤ _
        grind
      · grind

end OnlineRTSP.Branch
