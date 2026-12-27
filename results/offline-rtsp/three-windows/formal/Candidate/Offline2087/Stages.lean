import Candidate.Offline2087.Static

/-! §1.1 and §8.5. Timing, closure and all simultaneous suffix inequalities. -/
namespace Offline2087
open OnlineRTSP
variable {n : Nat}

structure Leg (n : Nat) where
  stop : Site n
  atTime : Rat
  bill : Rat
  serves : List (Fin n)

abbrev Plan (n : Nat) := List (Leg n)
def walkVia (d : Data n) (x y : Site n) (xs : List (Fin n)) :=
  Network.via (Network.geometry d) x y (xs.map some)

def Joined (I : Input n) (x : Site n) : Plan n → Prop
  | [] => x = none
  | s :: l =>
    (∀ i ∈ s.serves, I.r i ≤ s.atTime) ∧
    walkVia I.d x s.stop s.serves ≤ s.bill ∧ Joined I s.stop l

def clock (time : Rat) : Plan n → Rat
  | [] => time
  | s :: l => clock (max time s.atTime + s.bill) l

def paid (p : Plan n) := sumOn p Leg.bill
def service (p : Plan n) := p.flatMap Leg.serves

theorem paid_cons (x : Leg n) (p : Plan n) :
    paid (x :: p) = x.bill + paid p := rfl

theorem clock_fits (t U : Rat) (p : Plan n) :
    clock t p ≤ U ↔ t + paid p ≤ U ∧
      ∀ (a : Plan n) (v : Leg n) (z : Plan n), p = a ++ v :: z →
        v.atTime + paid (v :: z) ≤ U := by
  induction p generalizing t with
  | nil =>
    change t ≤ U ↔ (t+0 ≤ U ∧ _)
    simp [Rat.add_zero]
  | cons v p ih =>
    rw [clock,ih,paid_cons]
    constructor
    · rintro ⟨h,k⟩
      refine ⟨by grind,?_⟩
      intro a w z e
      cases a with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        rw [paid_cons]
        grind
      | cons b a => exact k a w z (List.cons.inj e).2
    · rintro ⟨h,k⟩
      have u := k [] v p rfl
      rw [paid_cons] at u
      exact ⟨by grind,fun a w z e => k (v::a) w z (by rw [e];rfl)⟩

theorem finish_enter (I : Input n) (x y : Site n) (t u : Rat)
    (l : List (Fin n)) (h : t + I.d.dist x y ≤ u) :
    finish I.d I.r x t l ≤ finish I.d I.r y u l := by
  cases l with
  | nil =>
    rw [finish,finish]
    have := I.d.tri x y none
    grind
  | cons i l =>
    rw [finish,finish]
    apply finish_monotone (fun _ => Rat.le_refl)
    have := I.d.tri x y (some i)
    grind

theorem segment (I : Input n) (hz : ZeroWork I.d)
    (x y : Site n) (t b u : Rat) (l tail : List (Fin n))
    (av : ∀ i ∈ l, I.r i ≤ t)
    (bud : t + walkVia I.d x y l ≤ u) (start : b ≤ t) :
    finish I.d I.r x b (l ++ tail) ≤ finish I.d I.r y u tail := by
  induction l generalizing x t b with
  | nil =>
    have eq : walkVia I.d x y [] = I.d.dist x y := Network.via_nil ..
    rw [eq] at bud
    exact finish_enter I x y b u tail (by grind)
  | cons i l ih =>
    change t + (I.d.dist x (some i) + walkVia I.d (some i) y l) ≤ u at bud
    rw [List.cons_append,finish]
    have a := I.d.nonneg x (some i)
    apply ih (some i) (t+I.d.dist x (some i))
    · intro j h
      have := av j (.tail _ h)
      grind
    · grind
    · have q := av i (.head _)
      rw [hz i]
      grind

theorem implement_stages (I : Input n) (hz : ZeroWork I.d) (x : Site n)
    (t : Rat) (p : Plan n) (h : Joined I x p) :
    finish I.d I.r x t (service p) ≤ clock t p := by
  induction p generalizing x t with
  | nil =>
    change x = none at h
    subst x
    change t + I.d.dist none none ≤ t
    rw [I.d.diag,Rat.add_zero];exact Rat.le_refl
  | cons v p ih =>
    obtain ⟨early,len,link⟩ := h
    rw [clock]
    change finish I.d I.r x t (v.serves ++ service p) ≤ _
    apply Rat.le_trans _ (ih v.stop _ link)
    apply segment I hz x v.stop (max t v.atTime)
    · intro i hi
      have := early i hi
      grind
    · grind
    · grind

def targetGamma : Rat := 41739/20000
def bucket : Rat := 1000000
def precision : Rat := 1/1000000000000000

theorem exact_constant :
    factor = targetGamma + (targetGamma+1) * (5 / (2*bucket)) := by
  unfold targetGamma bucket factor
  decide +kernel

theorem complete_tail_price (C U total before actual startAt : Rat)
    (scale : U ≤ 5/2*C)
    (whole : total ≤ C + U/bucket)
    (compare : startAt + (total-before) ≤ C + (1+1)*U/bucket)
    (row : actual ≤ targetGamma*total-before) :
    8000000000 * (startAt+actual) ≤ 16695661739*C := by
  unfold targetGamma bucket at *
  grind

theorem finish_from_table (I : Input n) (p : Plan (coreN I))
    (full : Full (service p)) (feas : Joined (core I) none p)
    (total : Rat) (whole : total ≤ optimum I + upper I/bucket)
    (first : paid p ≤ targetGamma * total)
    (joint : ∀ (a : Plan (coreN I)) v z, p = a ++ v::z →
      ∃ price : Rat,
        v.atTime+(total-price) ≤ optimum I + (1+1)*upper I/bucket ∧
        paid (v::z) ≤ targetGamma*total-price) :
    Good I (readOrder I (restore I (service p))) := by
  have ub := (fallback_spec I).2.2.2
  have nn : 0 ≤ optimum I := OPT_nonnegative I.d I.r
  have time : clock 0 p ≤ factor * optimum I := by
    apply (clock_fits ..).mpr
    constructor
    · unfold targetGamma bucket at *
      unfold factor
      grind
    · intro a v z e
      obtain ⟨price,h,g⟩ := joint a v z e
      exact (cost_equiv ..).mp (complete_tail_price _ _ _ _ _ _ ub whole h g)
  have run := implement_stages (core I) (core_zero I) none 0 p feas
  have lift := restore_cost I full
  have eq := core_opt I
  refine ⟨readOrder_valid I (restore_full I full),?_⟩
  change 8000000000 * finish I.d I.r none 0 (restore I (service p)) ≤ _
  unfold factor at time
  grind

end Offline2087
