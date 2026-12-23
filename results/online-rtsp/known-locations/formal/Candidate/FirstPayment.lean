import Candidate.OpeningRing
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}

variable {left : V → List V} {done need : List V} {q : Rat}


theorem face_discount {μ R L Y E : Rat} (nn : 0 ≤ μ) (y : 0 ≤ Y) (extra : 0 ≤ E)
    (price : μ ≤ L+E) (low : μ ≤ R) (high : R ≤ 3/2*μ)
    (pos : 0 ≤ q) (lim : q ≤ 1/5) :
    let A := max 0 (R-3/2*q*μ)
    A ≤ 3/2*μ ∧ (1-3/2*q)*μ ≤ A ∧ A+q*μ/2 ≤ (1-q)*L+q*Y+μ/2+E := by
  have := Rat.mul_le_mul_of_nonneg_right lim nn
  have := Rat.mul_le_mul_of_nonneg_left price (by grind : 0 ≤ 1-q)
  have := Rat.mul_nonneg pos nn
  have := Rat.mul_nonneg pos y
  have := Rat.mul_nonneg pos extra
  dsimp only;grind

theorem target_positive (d : Space V) (se : List (Ball V)) (s t : Stage V) (p : List (V × Rat))
    (o : V) (a : Ball V) (time : Rat) (nn : 0 ≤ q) (lim : q ≤ 1/5)
    (all : ∀ v, v ∈ pool) (uniq : pool.Nodup) :
    0 ≤ chargeTarget d pool se s t o p time a q := by
  have t0 : 0 ≤ original d se t o p a := nn_sum (fun _ _ => internal_positive ..)
  have y : 0 ≤ younger d se t o p time a := nn_sum (fun _ _ => internal_positive ..)
  have v : 0 ≤ muAt d pool se t a := Price.nonnegative all (uniq.filter _) _
  have := Rat.mul_nonneg (by grind : 0 ≤ 1-q) t0
  have := Rat.mul_nonneg nn y
  have := premium_nn d pool se s t o p a
  unfold chargeTarget;grind

def VisitTerms (d : Space V) (x : V) (need : List V) (r : V → Rat) (time q μ Z : Rat)
    (ready : Bool) (j : List V × List V) :=
  let A := overTime d x (3/2*q*μ) j.1
  let U := if ready then μ else 0
  Excursion.Duties need (laterThan r time) j ∧
  A+via d x x j.2 ≤ 3/2*μ ∧
  (1-3/2*q)*U ≤ A ∧ A+via d x x j.2+q*U/2 ≤ Z ∧
  (ready=true → j=(need,[]))

omit [DecidableEq V] in
theorem partial_payment {q μ Z : Rat} {z : List V × List V} {ready : Bool} (no : ¬ready=true)
    (k : Excursion.Duties need (laterThan r time) z) (high : via d x x need ≤ 3/2*μ)
    (funds : 0 ≤ 3/2*q*μ)
    (cmp : Excursion.outlay d x (3/2*q*μ) z ≤ Z ∨ via d x x need ≤ Z) :
    VisitTerms d x need r time q μ Z ready
      (if Excursion.outlay d x (3/2*q*μ) z ≤ via d x x need then z else ([],need)) := by
  let B := 3/2*q*μ
  have rule (u : List V × List V) (k : Excursion.Duties need (laterThan r time) u)
      (v : Excursion.outlay d x B u ≤ via d x x need) (w : Excursion.outlay d x B u ≤ Z) :
      VisitTerms d x need r time q μ Z ready u := by
    have paid : 0 ≤ overTime d x B u.1 := by unfold overTime;grind
    refine ⟨k,Rat.le_trans v high,?_,?_,fun a => False.elim (no a)⟩
    · rw [ite_eq_right no,Rat.mul_zero];exact paid
    · rw [ite_eq_right no,Rat.mul_zero]
      change Excursion.outlay d x B u+0/2 ≤ Z;grind
  split
  · rename_i le
    exact rule z k le (by unfold B;grind)
  · rename_i gt
    have eq : Excursion.outlay d x B ([],need)=via d x x need := by
      simp only [Excursion.outlay,via_nil,d.diag];unfold B;grind
    exact rule _ (wait_legal ..) (by rw [eq];exact Rat.le_refl) (by rw [eq];grind)

end OnlineRTSP.Geo
