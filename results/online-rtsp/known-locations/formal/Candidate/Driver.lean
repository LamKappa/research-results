import Candidate.PhysicalInfimum

/-! A causal table can be run without asking for the time of the next
    notification. The clock announces a public timeout 2t+1, with strict
    priority for messages at equality. The wakeup belongs to the environment.
    The controller sees a timestamp and the delivered messages. -/
namespace OnlineRTSP
variable {n : Nat}

abbrev Snapshot (n : Nat) := Fin n → Option Rat

def Valid (r : Calendar n) : Prop := ∀ i, 0 ≤ r i

def Knows (f : Calendar n → Log n) : Prop :=
  ∀ r s, Valid r → Valid s → ∀ t, SameUntil r s t →
    through t (f r) = through t (f s)

def before (u : Rat) (w : Log n) := w.takeWhile fun e => decide (e.atTime < u)
def later (u : Rat) (w : Log n) := w.dropWhile fun e => decide (e.atTime < u)

theorem split_log (u : Rat) (w : Log n) : before u w ++ later u w = w :=
  List.takeWhile_append_dropWhile

theorem prefix_cut {u t : Rat} {w : Log n} (h : t < u)
    (h' : ∀ e ∈ w, e.atTime < u → e.atTime ≤ t) : before u w = through t w := by
  induction w with
  | nil => rfl
  | cons e es ih =>
    have a := h' e (List.mem_cons_self ..)
    have b := ih (fun q hq => h' q (.tail _ hq))
    by_cases z : e.atTime < u
    · have l := a z
      simpa [before,List.takeWhile,through,z,l] using congrArg (List.cons e) b
    · have l : ¬ e.atTime ≤ t := by grind
      simp [before,List.takeWhile,through,z,l]

theorem last_earlier (u : Rat) (w : Log n) :
    ∃ t, t < u ∧ ∀ e ∈ w, e.atTime < u → e.atTime ≤ t := by
  induction w with
  | nil => exact ⟨u-1,by grind,by simp⟩
  | cons a as ih =>
    obtain ⟨t,k,p⟩ := ih
    by_cases z : a.atTime < u
    · refine ⟨max t a.atTime,by grind,?_⟩
      intro e h l
      rcases List.mem_cons.mp h with rfl|h
      · grind
      · have := p e h l;grind
    · exact ⟨t,k,by intro e h; rcases List.mem_cons.mp h with rfl|h <;> grind⟩

theorem strict_prefix {x y : Log n} {u : Rat}
    (h : ∀ t, t < u → through t x = through t y) :
    before u x = before u y := by
  obtain ⟨t,b,hit⟩ := last_earlier u (x++y)
  rw [prefix_cut b (fun e he => hit e (List.mem_append.mpr (.inl he))),
      prefix_cut b (fun e he => hit e (List.mem_append.mpr (.inr he))), h t b]

theorem later_before {a b : Rat} (k : a ≤ b) (w : Log n) :
    later a (before b w) = before b (later a w) := by
  induction w with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.atTime < a
    · have l : e.atTime < b := by grind
      simpa [later,before,List.takeWhile,List.dropWhile,h,l] using ih
    · by_cases l : e.atTime < b <;>
        simp [before,later,List.takeWhile,List.dropWhile,h,l]

theorem later_twice {a b : Rat} (k : a ≤ b) (w : Log n) :
    later b (later a w) = later b w := by
  induction w with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.atTime < a
    · have l : e.atTime < b := by grind
      simpa [later,List.dropWhile,h,l] using ih
    · simp [later,List.dropWhile,h]

theorem later_start {d : Data n} {r : Calendar n} {w : Log n} (h : Good d r w) :
    later 0 w = w := by
  cases w with
  | nil => rfl
  | cons e rest =>
    rcases e with ⟨a,x⟩
    have z : 0 ≤ a := by
      have l := h.1
      cases x <;> rw [realize,ran] at l <;> exact l.1
    have v : ¬a < 0 := by grind
    simp [later,List.dropWhile,v]

def alarm (t : Rat) : Rat := t+t+1
def dummy (t : Rat) (o : Snapshot n) : Calendar n :=
  fun i => (o i).getD (alarm t + 1)
def pending (r : Calendar n) (t : Rat) := (List.finRange n).filter (fun i => decide (t < r i))

theorem mem_pending {r : Calendar n} {t : Rat} {i : Fin n} :
    i ∈ pending r t ↔ t < r i := by simp [pending,List.mem_finRange]

def wakeAt (r : Calendar n) (t : Rat) : List (Fin n) → Rat
  | [] => alarm t
  | i :: is => min (r i) (wakeAt r t is)

def wake (r : Calendar n) (t : Rat) := wakeAt r t (pending r t)

theorem wake_spec (r : Calendar n) {t : Rat} (ht : 0 ≤ t) :
    t < wake r t ∧ wake r t ≤ alarm t ∧
      (∀ i, t < r i → wake r t ≤ r i) ∧
      (wake r t = alarm t ∨ ∃ i, t < r i ∧ r i = wake r t) := by
  have aux : ∀ xs : List (Fin n), (∀ i ∈ xs, t < r i) →
      t < wakeAt r t xs ∧ wakeAt r t xs ≤ alarm t ∧
      (∀ i ∈ xs, wakeAt r t xs ≤ r i) ∧
      (wakeAt r t xs = alarm t ∨ ∃ i, t < r i ∧ r i = wakeAt r t xs) := by
    intro xs all
    induction xs with
    | nil => rw [wakeAt];unfold alarm;grind
    | cons i is ih =>
      have p := all i (List.mem_cons_self ..)
      obtain ⟨f,k,b,w⟩ := ih (fun j hj => all _ (.tail _ hj))
      simp only [wakeAt,Rat.min_def]
      split
      · exact ⟨p,by grind,by intro j h;rcases List.mem_cons.mp h with rfl|h <;> grind,
               .inr ⟨i,p,rfl⟩⟩
      · exact ⟨f,k,by intro j h;rcases List.mem_cons.mp h with rfl|h <;> grind,w⟩
  obtain ⟨a,b,c,e⟩ := aux (pending r t) (fun _ h => mem_pending.mp h)
  exact ⟨a,b,fun i h => c i (mem_pending.mpr h),e⟩

theorem dummy_valid {r : Calendar n} (hr : Valid r) {t : Rat} (ht : 0 ≤ t) :
    Valid (dummy t (Released r t)) := by
  intro i
  have := hr i
  simp only [dummy,Released,alarm]
  split <;> simp only [Option.getD] <;> grind

theorem dummy_same (r : Calendar n) {t u : Rat} (ht : 0 ≤ t) (hu : u < wake r t) :
    SameUntil r (dummy t (Released r t)) u := by
  obtain ⟨_,l,p,_⟩ := wake_spec r ht
  intro i
  by_cases a : r i ≤ t
  · simp [Released,dummy,a]
  · have b := p i (by grind)
    have c : ¬ r i ≤ u := by grind
    have d : ¬ alarm t + 1 ≤ u := by grind
    simp [Released,dummy,a,c,d]

theorem dummy_done {r : Calendar n} {t : Rat} (h : pending r t = []) :
    dummy t (Released r t) = r := by
  funext i
  have a : r i ≤ t := by
    have p := mem_pending (r:=r) (t:=t) (i:=i)
    rw [h] at p
    grind
  simp [dummy,Released,a]

/-- The sentinel is after the public timeout. All future planned decisions
    are discarded when the next message or timeout interrupts the clock. -/
def preview (play : Calendar n → Log n) (t : Rat) (o : Snapshot n) : Log n :=
  later t (play (dummy t o))

theorem window_exact {r : Calendar n} {t : Rat} (hr : Valid r) (ht : 0 ≤ t)
    {play : Calendar n → Log n} (hc : Knows play) :
    before (wake r t) (preview play t (Released r t)) ++ later (wake r t) (play r) =
      later t (play r) := by
  have le : t ≤ wake r t := by have := (wake_spec r ht).1;grind
  have h : before (wake r t) (play (dummy t (Released r t))) =
      before (wake r t) (play r) :=
    strict_prefix (fun u hu =>
      (hc r _ hr (dummy_valid hr ht) u (dummy_same r ht hu)).symm)
  unfold preview
  rw [← later_before le, h,later_before le,← later_twice le (play r),split_log]

end OnlineRTSP
