import Candidate.Offline2087.Physical
/-! Continuous-time interpretation. A timestamp need not be supplied by
a rational number. Only comparisons of the form "time is at least q",
for a rational q, occur here. This even permits non-Archimedean bounds.
The proof does not choose any irrational wait on behalf of the algorithm. -/
namespace Offline2087.Clock
open OnlineRTSP
variable {n : Nat}
abbrev Instant := Rat → Prop
def lower (q : Rat) : Instant := fun a => a≤q
def after (s : Instant) (x : Rat) : Instant := fun a => s (a-x)
def leg (s : Instant) (x : Rat) (t : Instant) := ∀ a, s a → t (a+x)
def closedDown (b : Instant) := ∀ a v, a≤v → b v → b a

/-- The comparison schedule may include waiting and arbitrary detours between
two consecutive formal services, including before the first and after the last. -/
inductive Run (d : Data n) (r : Calendar n) :
    Site n → Instant → List (Fin n) → Instant → Prop where
  | stop {x t e} (back : leg t (d.dist x none) e) : Run d r x t [] e
  | serve {x t i b l e}
      (drive : leg t (d.dist x (some i)) b)
      (openAt : b (r i))
      (rest : Run d r (some i) (after b (d.work i)) l e) :
      Run d r x t (i::l) e

def Admissible (d : Data n) (r : Calendar n) (e : Instant) :=
  closedDown e ∧ ∃ l, Full l ∧ Run d r none (lower 0) l e

theorem direct_le {d : Data n} {r : Calendar n} {x : Site n} {t e : Instant}
    {l : List (Fin n)} (h : Run d r x t l e) {a : Rat} (p : t a) :
    e (finish d r x a l) := by
  induction h generalizing a with
  | stop k => exact k a p
  | @serve x t i b l e drive openAt _ ih =>
    rw [finish]
    apply ih
    rw [after,show max (a+d.dist x (some i)) (r i)+d.work i-d.work i=
      max (a+d.dist x (some i)) (r i) by grind,Rat.max_def]
    split
    · exact openAt
    · exact drive a p

theorem directRun (d : Data n) (r : Calendar n) (x : Site n) (t : Rat) (l : List (Fin n)) :
    Run d r x (lower t) l (lower (finish d r x t l)) := by
  induction l generalizing x t with
  | nil => exact .stop (fun _ k => Rat.add_le_add_right.mpr k)
  | cons i l ih =>
    let b := max (t+d.dist x (some i)) (r i)
    apply Run.serve (b:=lower b)
    · intro a h;change a≤t at h;change _≤b;unfold b;grind
    · change r i≤b;unfold b;grind
    · have eq : after (lower b) (d.work i)=lower (b+d.work i) := by
        funext a;apply propext;unfold after lower;grind
      rw [eq]
      exact ih _ _

theorem minimum (d : Data n) (r : Calendar n) :
    Admissible d r (lower (OPT d r)) ∧ ∀ e, Admissible d r e → e (OPT d r) := by
  refine ⟨⟨fun _ _ a b => Rat.le_trans a b,_,optimum_full d r,directRun d r none 0 _⟩,?_⟩
  rintro e ⟨h,l,v,t⟩
  exact h _ _ (OPT_le_order d r v) (direct_le t (a:=0) Rat.le_refl)

theorem exact_value (d : Data n) (r : Calendar n) (u : Rat) :
    u=OPT d r ↔ Admissible d r (lower u) ∧ ∀ e, Admissible d r e → e u := by
  obtain ⟨p,q⟩ := minimum d r
  exact ⟨fun k => by rw [k];exact ⟨p,q⟩,
    fun ⟨x,y⟩ => Rat.le_antisymm (y _ p) (q _ x)⟩
end Offline2087.Clock
