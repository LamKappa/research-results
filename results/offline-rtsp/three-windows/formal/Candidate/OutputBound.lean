import Candidate.Budget

namespace OnlineRTSP
variable {α : Type} {n l m z : Nat} {d : Data n} {r : Calendar n}

/-- Bound on the number and binary component widths of the stamped commands. -/
structure Short (m : Nat) (w : Log n) : Prop where
  count : w.length ≤ m
  stamps : ∀ e ∈ w, width e.atTime ≤ m

theorem Short.enlarge {w : Log n} (e : Short m w) (h : m ≤ z) : Short z w :=
  ⟨Nat.le_trans e.count h, fun x a => Nat.le_trans (e.stamps x a) h⟩

theorem Short.of_head {w v : Log n} (e : Short m (w++v)) : Short m w := by
  have f := e.count
  rw [List.length_append] at f
  exact ⟨by omega,fun x hx => e.stamps x (List.mem_append.mpr (.inl hx))⟩

theorem Short.of_tail {w v : Log n} (e : Short m (w++v)) : Short m v := by
  have f := e.count
  rw [List.length_append] at f
  exact ⟨by omega,fun x hx => e.stamps x (List.mem_append.mpr (.inr hx))⟩

theorem Short.stamped (h : Controlled d r l) {w : Log n} (s : Short m w)
    (p : Pose n) : width (arrive d p (realize w)).now ≤ max (width p.now) (m+l+1) := by
  induction w generalizing p with
  | nil => simp [realize];omega
  | cons a w ih =>
    have a₁ := s.stamps a (List.mem_cons_self ..)
    have a₂ := s.count
    rw [List.length_cons] at a₂
    have more : Short m w := ⟨by omega,fun e u => s.stamps _ (.tail _ u)⟩
    rcases a with ⟨t,y⟩
    change width t ≤ m at a₁
    cases y with
    | go j =>
      have c := h.arc p.site j
      have b := width_add t (d.dist p.site j)
      specialize ih more ⟨j,t+d.dist p.site j⟩
      simp only [realize,arrive_cons,next]
      simp only at ih
      omega
    | job i =>
      have c := h.service i
      have b := width_add t (d.work i)
      specialize ih more ⟨p.site,t+d.work i⟩
      simp only [realize,arrive_cons,next]
      simp only at ih
      omega

theorem Short.close (h : Controlled d r l) {w : Log n} (s : Short m w) :
    width (makespan d w) ≤ m+l+1 := by
  have := s.stamped h (start n)
  simpa [makespan,elapsed,start,width_zero] using this

theorem shortened_short (h : Controlled d r l) {w : Log n} (s : Short m w) :
    Short (m+l+1) (shortened d w) := by
  obtain ⟨more,eq⟩ := trim_prefix n w
  have k : Short m (trim n w) := Short.of_head (eq ▸ s : Short m (trim n w++more))
  have q := k.count
  constructor
  · simp only [shortened,List.length_append,List.length_cons,List.length_nil];omega
  · intro e mem
    rcases List.mem_append.mp mem with a|a
    · have := k.stamps e a;omega
    · rw [List.mem_singleton] at a
      subst e
      exact k.close h

theorem flat_length_bound {β : Type} (xs : List α) (f : α → List β)
    (k : Nat) (bound : ∀ i, (f i).length ≤ k) :
    (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := bound x;omega

theorem cluster_size (d : Data n) (x : Site (size d)) : (cluster d x).length ≤ n := by
  simpa [cluster] using
    List.length_filter_le (fun i => decide (locate d i=x)) (List.finRange n)

def stretch (l m : Nat) := m*(3*l+1) + (3*l+1) + m+l+1

theorem restored_short (h : Controlled d r l) {w : Log (size d)} (s : Short m w) :
    Short (stretch l m) (restored d r w) := by
  have v := h.dim
  have up : ∀ u : Record (Act (size d)), (explodeRecord d u).length ≤ 3*l+1 := by
    rintro ⟨t,a⟩
    cases a with
    | go y => simp [explodeRecord]
    | job i =>
      rw [explodeRecord,together_length]
      have := cluster_size d (some i);omega
  have n₁ := Nat.le_trans (flat_length_bound w _ _ up) (Nat.mul_le_mul_right _ s.count)
  have n₂ := cluster_size d none
  have dep : width (depotDate d r) ≤ l := h.latest _
  have mask := s.close h.reduced
  have z := width_max (makespan (reduced d) w) (depotDate d r)
  constructor
  · simp only [restored,List.length_append,explode,homeBlock,List.length_cons,together_length,stretch]
    omega
  · intro e mem
    unfold stretch
    rcases List.mem_append.mp mem with a|a
    · obtain ⟨u,hu,hit⟩ := List.mem_flatMap.mp a
      rw [explode_time d u _ hit]
      have := s.stamps u hu;omega
    · unfold homeBlock at a
      rcases List.mem_cons.mp a with eq|eq
      · subst e; simp only;omega
      · rw [together_same _ _ _ e eq];omega

theorem legs_length (x : Site n) (w : Log n) : (legs x w).length ≤ w.length := by
  induction w generalizing x with
  | nil => simp [legs]
  | cons u us ih =>
    rcases u with ⟨t,y⟩
    cases y with
    | go z => rw [legs];have := ih z; split <;> simp only [List.length_cons] <;> omega
    | job i => rw [legs,List.length_cons];have := ih x;omega

theorem legs_stamp (x : Site n) (w : Log n) (s : ∀ e ∈ w, width e.atTime ≤ m) :
    ∀ u ∈ legs x w, width u.atTime ≤ m := by
  induction w generalizing x with
  | nil => simp [legs]
  | cons u us ih =>
    have old := s u (List.mem_cons_self ..)
    have k := fun v => ih v (fun e h => s e (.tail _ h))
    rcases u with ⟨a,h⟩
    cases h with
    | job i => exact k x
    | go y =>
      rw [legs]
      split
      · exact k y
      · intro q h
        rcases List.mem_cons.mp h with rfl|h
        · exact old
        · exact k y q h

theorem departure_width (h : Controlled d r l) (x i : Site n) (t b : Rat) :
    width (depart d r x t b i) ≤ max (max (width t) (width b)) l + l+3 := by
  unfold depart
  apply Nat.le_trans (width_max ..)
  have a := h.half_width x
  have q := width_add b (half d x)
  cases i with
  | none => rw [readyToLeave];omega
  | some j =>
    rw [readyToLeave]
    have v := h.release j
    have p := h.service j
    have w := width_max t (r j)
    have c := width_add (max t (r j)) (d.work j)
    omega

def flightBound (l m k : Nat) := max m l + k*(2*l+4)

theorem transfer_stamp (h : Controlled d r l) {x : Site n} {u : Owed n}
    {t : Rat} {us : Flights n} (times : ∀ e ∈ us, width e.atTime ≤ m)
    (clock : width t ≤ m) :
    ∀ e ∈ transfer d r x t u us, width e.atTime ≤ flightBound l m us.length := by
  induction us generalizing x t u m with
  | nil => simp [transfer]
  | cons e es ih =>
    rcases e with ⟨b,y⟩
    have sb : width b ≤ m := times _ (List.mem_cons_self ..)
    let i := admit r u x b
    let a := depart d r x t b i
    have v : width a ≤ max m l + l+3 := by have := departure_width h x i t b;unfold a;omega
    have mid : width (a+d.dist x y) ≤ max m l + (2*l+4) := by
      have := width_add a (d.dist x y)
      have := h.arc x y;omega
    intro f hf
    unfold flightBound
    rw [List.length_cons,Nat.succ_mul]
    rw [transfer] at hf
    rcases List.mem_append.mp hf with head|tail
    · change f ∈ visit d r x t b i y at head
      have vm : ∀ j, width (max t (r j)) ≤ max m l := by
        intro j; have h₁ := h.release j;have h₂ := width_max t (r j);omega
      unfold a at v
      generalize i = k at v head
      cases k with
      | none => simp only [visit,List.mem_singleton] at head;subst f;simp only;omega
      | some j =>
        simp [visit] at head
        rcases head with rfl|rfl <;> simp only <;> have := vm j <;> omega
    · have bound : ∀ z ∈ es, width z.atTime ≤ max m l + (2*l+4) :=
        fun z hz => by have := times z (.tail _ hz);omega
      have val := ih (x:=y) (u:=debit u i) bound mid f tail
      unfold flightBound at val
      omega

theorem project_short (h : Controlled d r l) {w : Log n} (s : Short m w) :
    Short (2*m + flightBound l (m+1) m) (project d r w) := by
  constructor
  · have := project_length d r w;have := s.count;omega
  · intro e he
    have b : ∀ z ∈ legs none w, width z.atTime ≤ m+1 :=
      fun z h => Nat.le_succ_of_le (legs_stamp none w s.stamps z h)
    have p := transfer_stamp h (x:=none) (u:=List.finRange n)
      (t:=0) b (by rw [width_zero];omega) e he
    have cnt := Nat.le_trans (legs_length none w) s.count
    have k := Nat.mul_le_mul_right (2*l+4) cnt
    unfold flightBound at *
    omega

end OnlineRTSP
