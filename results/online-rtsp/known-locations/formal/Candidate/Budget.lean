import Candidate.Encoding

namespace OnlineRTSP
variable {n l : Nat} {d : Data n} {r : Calendar n}

theorem Controlled.half_width (h : Controlled d r l) (x : Site n) :
    width (half d x) ≤ l+2 := by
  cases x with
  | none => rw [half,width_zero];omega
  | some i =>
    rw [half]
    have a := width_div (d.work i) 2
    have b := h.service i
    rw [width_two] at a;omega

theorem Controlled.shadow (h : Controlled d r l) :
    Controlled (OnlineRTSP.shadow d) (shifted d r) (3*l+6) := by
  refine ⟨by have := h.dim;omega,?_,?_,?_⟩
  · intro x y
    change width (edge d x y) ≤ _
    unfold edge
    split
    · rw [width_zero];omega
    · have a := h.half_width x
      have b := h.half_width y
      have c := h.arc x y
      have v := width_add (half d x) (d.dist x y)
      have t := width_add (half d x+d.dist x y) (half d y)
      omega
  · intro i;rw [shadow_work,width_zero];omega
  · intro i
    unfold shifted
    have a := h.release i
    have b := h.half_width (some i)
    have := width_add (r i) (half d (some i))
    omega

theorem Controlled.reduced (h : Controlled d r l) :
    Controlled (OnlineRTSP.reduced d) (grouped d r) l := by
  refine ⟨by have := h.dim; have := size_le d; omega,
    fun x y => h.arc (expandSite d x) (expandSite d y), ?_, fun i => h.release (winner d r i)⟩
  intro i
  change width 0 ≤ _
  rw [width_zero]
  have := h.dim
  omega

theorem normalized_input (d : Data n) (r : Calendar n) :
    inputBits (reduced (shadow d)) (grouped (shadow d) (shifted d r)) ≤
        frameBound (3*inputBits d r + 6) :=
  (input_controls d r).shadow.reduced.frame

theorem Controlled.latest (h : Controlled d r l) (u : List (Fin n)) :
    width (OnlineRTSP.latest r u) ≤ l := by
  induction u with
  | nil =>
    rw [OnlineRTSP.latest,width_zero]
    have := h.dim
    omega
  | cons j js ih =>
    rw [OnlineRTSP.latest]
    exact Nat.le_trans (width_max ..) (Nat.max_le.mpr ⟨h.release j,ih⟩)

theorem Controlled.placeholder (h : Controlled d r l) (t : Rat) :
    Controlled d (dummy t (Released r t)) (max l (width t+6)) := by
  refine ⟨Nat.le_trans h.dim (Nat.le_max_left ..),
    fun x y => Nat.le_trans (h.arc x y) (Nat.le_max_left ..),
    fun i => Nat.le_trans (h.service i) (Nat.le_max_left ..),?_⟩
  intro i
  have b := width_add (alarm t) 1
  have c := width_alarm t
  have v := h.release i
  rw [width_one] at b
  simp only [dummy,Released]
  split <;> simp only [Option.getD] <;> omega

inductive Clock : Calendar n → Nat → Rat → Prop
  | init (r : Calendar n) : Clock r 0 0
  | step {r : Calendar n} {j t} (past : Clock r j t) (more : pending r t ≠ []) :
      Clock r (j+1) (wake r t)

theorem Clock.time {j t} (h : Clock r j t) : 0 ≤ t := by
  induction h with
  | init => exact Rat.le_refl
  | step _ _ ih => have := (wake_spec r ih).1;grind

theorem Clock.width_time {j t} (h : Clock r j t) (hi : Controlled d r l) :
    width t ≤ l+4*j := by
  induction h with
  | init => rw [width_zero];have := hi.dim;omega
  | @step j t past _ ih =>
    have before := ih
    rcases (wake_spec r past.time).2.2.2 with eq|⟨i,_,eq⟩
    · rw [eq];have := width_alarm t;omega
    · rw [←eq];have := hi.release i;omega

/-- Bound all visited clocks, independent of any hidden polynomial sizes. -/
theorem Clock.rank {j t} (h : Clock r j t) :
    ∃ k, j+(pending r t).length+k ≤ n+calendarBits r ∧ ∀ i, r i ≤ deadline t k := by
  induction h with
  | init =>
    have e : (pending r 0).length ≤ n := by
      simpa [pending] using List.length_filter_le (fun i => decide (0 < r i)) (List.finRange n)
    exact ⟨calendarBits r,by omega,deadline_covers r⟩
  | @step j t past more ih =>
    obtain ⟨k,l,b⟩ := ih
    obtain ⟨up,_,_,who⟩ := wake_spec r past.time
    have e : t ≤ wake r t := by grind
    rcases who with z|h
    · cases k with
      | zero =>
        apply False.elim
        apply more
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro i hi
        rw [mem_pending] at hi
        have := b i
        rw [deadline] at this;grind
      | succ k =>
        have := (pending_order r e).length_le
        refine ⟨k,by omega,?_⟩
        rw [z]
        exact b
    · have := pending_shrinks r h
      exact ⟨k,by omega,fun i => Rat.le_trans (b _) (deadline_mono _ e)⟩

def windowWidth (l : Nat) := 9*l+6

theorem Clock.resources {j t} (h : Clock r j t) (d : Data n) :
    j ≤ 2*inputBits d r ∧ width t ≤ 9*inputBits d r ∧
    Controlled d (dummy t (Released r t)) (windowWidth (inputBits d r)) := by
  obtain ⟨k,less,_⟩ := h.rank
  have a := calendar_bound d r
  have b := request_bound d r
  have hi := input_controls d r
  have c := h.width_time hi
  have hz := hi.placeholder t
  unfold windowWidth
  refine ⟨by omega,by omega,by have := hz.dim;omega,?_,?_,?_⟩
  · intro x y;have := hz.arc x y;omega
  · intro i; have := hz.service i;omega
  · intro i; have := hz.release i;omega

theorem core_call_width {j t} (h : Clock r j t) (d : Data n) :
    let s := dummy t (Released r t)
    inputBits (reduced (shadow d)) (grouped (shadow d) (shifted d s)) ≤
      frameBound (3*windowWidth (inputBits d r)+6) :=
  (h.resources d).2.2.shadow.reduced.frame

end OnlineRTSP
