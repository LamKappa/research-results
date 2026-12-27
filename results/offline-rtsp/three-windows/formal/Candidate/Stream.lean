import Candidate.Driver

namespace OnlineRTSP
variable {n : Nat}

theorem pending_order (r : Calendar n) {t u : Rat} (h : t ≤ u) :
    (pending r u).Sublist (pending r t) := by
  suffices ∀ l : List (Fin n),
      (l.filter fun i => decide (u < r i)).Sublist (l.filter fun i => decide (t < r i))
      from this _
  intro l
  induction l with
  | nil => exact .slnil
  | cons i is ih =>
    by_cases k : u < r i
    · have vk : t < r i := by grind
      simpa [List.filter,k,vk] using List.Sublist.cons_cons i ih
    · by_cases j : t < r i
      · simpa [List.filter,k,j] using List.Sublist.cons i ih
      · simpa [List.filter,k,j] using ih

theorem pending_shrinks (r : Calendar n) {t u : Rat}
    (e : ∃ i, t < r i ∧ r i = u) : (pending r u).length < (pending r t).length := by
  obtain ⟨i,hi,rfl⟩ := e
  have sub := pending_order r (t:=t) (u:=r i) (by grind)
  have lt := sub.length_le
  have ne : (pending r (r i)).length ≠ (pending r t).length := by
    intro eq
    have m : i ∈ pending r t := mem_pending.mpr hi
    rw [←sub.length_eq.mp eq,mem_pending] at m
    grind
  omega

def deadline (t : Rat) : Nat → Rat
  | 0 => t
  | k+1 => deadline (alarm t) k

theorem deadline_mono {s t : Rat} (k : Nat) (st : s ≤ t) : deadline s k ≤ deadline t k := by
  induction k generalizing t s with
  | zero => exact st
  | succ k ih =>
    rw [deadline,deadline]
    apply ih
    unfold alarm;grind

def ClosedView (o : Snapshot n) : Bool := (List.finRange n).all fun i => (o i).isSome

theorem view_closed (r : Calendar n) (t : Rat) :
    ClosedView (Released r t) = true ↔ pending r t = [] := by
  rw [ClosedView,List.all_eq_true]
  constructor
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    specialize h i (List.mem_finRange i)
    rw [mem_pending] at hi
    have ne : ¬ r i ≤ t := by grind
    simp [Released,ne] at h
  · intro h i _
    have ne : ¬t < r i := by rw [←mem_pending,h];simp
    have le : r i ≤ t := by grind
    simp [Released,le]

/-- Evaluation by the environment. Each window uses a plan prepared from
    the current snapshot. A notice at the alarm wins ties; no command with
    that timestamp has been started on the old plan. Fuel only bounds the
    number of windows in this evaluator, not the cost of computing a plan. -/
def stream (play : Calendar n → Log n) (r : Calendar n) (t : Rat) :
    Nat → Option (Log n)
  | 0 => none
  | k+1 =>
    let o := Released r t
    let plan := preview play t o
    if ClosedView o then some plan
    else (stream play r (wake r t) k).map (before (wake r t) plan ++ ·)

theorem stream_finishes {play : Calendar n → Log n} (hc : Knows play)
    {r : Calendar n} (hr : Valid r) {t : Rat} (ht : 0 ≤ t)
    {fuel k : Nat} (enough : (pending r t).length + k < fuel)
    (late : ∀ i, r i ≤ deadline t k) :
    stream play r t fuel = some (later t (play r)) := by
  induction fuel generalizing t k with
  | zero => omega
  | succ f ih =>
    rw [stream]
    by_cases full : pending r t = []
    · have eq := (view_closed r t).mpr full
      simp only [eq,ite_true,preview,dummy_done full]
    · have ne : ¬ClosedView (Released r t) = true := fun e => full ((view_closed r t).mp e)
      simp only [ne]
      obtain ⟨nextTime,_,_,advance⟩ := wake_spec r ht
      have hw : 0 ≤ wake r t := by grind
      have le : t ≤ wake r t := by grind
      have step : stream play r (wake r t) f = some (later (wake r t) (play r)) := by
        rcases advance with alarmed|notified
        · have weak := (pending_order r le).length_le
          cases k with
          | zero =>
            have empty : pending r t = [] := by
              apply List.eq_nil_iff_forall_not_mem.mpr
              intro i hi
              rw [mem_pending] at hi
              have u := late i
              rw [deadline] at u
              grind
            contradiction
          | succ k =>
            apply ih hw (k:=k) (by omega)
            intro i
            simpa only [deadline,alarmed] using late i
        · have weak := pending_shrinks r notified
          exact ih hw (k:=k) (by omega)
            (fun i => Rat.le_trans (late i) (deadline_mono k le))
      rw [step]
      simp only [Option.map_some]
      rw [window_exact hr ht hc]
      rfl

def digits (k : Nat) : Nat := k.log2 + 1
def mag (t : Rat) : Nat := digits t.num.natAbs
def ratBits (x : Rat) := 1 + mag x + digits x.den

def totalBits {α : Type} (w : α → Nat) : List α → Nat
 | [] => 0
 | a::as => w a + totalBits w as

theorem totalBits_dominates {α : Type} (w : α → Nat) {v : α} {l : List α}
    (h : v ∈ l) : w v ≤ totalBits w l := by
  induction l with
  | nil => contradiction
  | cons j js ih =>
    rw [totalBits]
    rcases List.mem_cons.mp h with e|h
    · subst v;omega
    · have := ih h;omega

def calendarBits (r : Calendar n) : Nat := totalBits (fun i => ratBits (r i)) (List.finRange n)

theorem mag_bounded (t : Rat) : t.num.natAbs < 2^mag t := by
  by_cases h : t.num.natAbs = 0
  · simp [mag,digits,h]
  · exact (Nat.log2_lt h).mp (by unfold mag digits;omega)

theorem le_num_size (t : Rat) : t ≤ (t.num.natAbs : Rat) := by
  rw [Rat.le_iff]
  change t.num * 1 ≤ (t.num.natAbs : Int) * (t.den : Int)
  have z := t.den_nz
  have m := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ (t.den : Int) by omega)
              (show (0:Int) ≤ (t.num.natAbs : Int) by omega)
  omega

theorem alarm_formula (k : Nat) (t : Rat) :
    deadline t k + 1 = ((2^k : Nat) : Rat)*(t+1) := by
  induction k generalizing t with
  | zero =>
    rw [deadline]
    rw [Nat.pow_zero]
    grind
  | succ k ih =>
    rw [deadline,ih,Nat.pow_succ,Rat.natCast_mul]
    unfold alarm
    grind

theorem deadline_covers (r : Calendar n) (i : Fin n) :
    r i ≤ deadline 0 (calendarBits r) := by
  have hm := totalBits_dominates (fun j => ratBits (r j)) (List.mem_finRange i)
  change ratBits (r i) ≤ calendarBits r at hm
  have le : mag (r i) ≤ calendarBits r := by unfold ratBits at hm;omega
  have h : (r i).num.natAbs < 2^calendarBits r :=
    Nat.lt_of_lt_of_le (mag_bounded _) (Nat.pow_le_pow_right (by decide) le)
  have v := Rat.natCast_le_natCast.mpr (show (r i).num.natAbs+1 ≤ 2^calendarBits r from h)
  rw [Rat.natCast_add] at v
  have eq := alarm_formula (calendarBits r) 0
  have lt := le_num_size (r i)
  grind

theorem realize_online {d : Data n} {r : Calendar n} {play : Calendar n → Log n}
    (h : Good d r (play r)) (hr : Valid r) (hc : Knows play) :
    stream play r 0 (n + calendarBits r + 1) = some (play r) := by
  have hlen : (pending r 0).length ≤ n :=
    by simpa [pending] using List.length_filter_le (fun i => decide (0 < r i)) (List.finRange n)
  rw [stream_finishes hc hr (by grind) (k:=calendarBits r) (by omega) (deadline_covers r)]
  rw [later_start h]

end OnlineRTSP
