import Candidate.Expand

namespace OnlineRTSP
variable {k n : Nat}

theorem sumOn_add {α} (l : List α) (f g : α → Rat) :
    sumOn l (fun i => f i + g i) = sumOn l f + sumOn l g := by
  induction l with
  | nil => simp [sumOn,Rat.add_zero]
  | cons x xs ih =>
    change f x + g x + sumOn xs (fun i => f i + g i) =
      f x + sumOn xs f + (g x + sumOn xs g)
    rw [ih];grind

theorem mean_add (f g : Seed k → Rat) :
    mean (fun i => f i + g i) = mean f + mean g := by
  unfold mean
  rw [sumOn_add,Rat.div_def,Rat.div_def,Rat.div_def,Rat.add_mul]

theorem mean_bounded {p : Seed k → Rat} {a : Rat} (h : ∀ s, p s ≤ a) : mean p ≤ a :=
  Rat.le_trans (mean_mono (g:=fun _ => a) h) (by rw [mean_constant];exact Rat.le_refl)

def liftLocations (d : Data n) (g : Seed k → Calendar (size d) → Log (size d))
    (s : Seed k) := expandPlay d (g s)

theorem locations_ok {d : Data n} (zero : ZeroWork d)
    {g : Seed k → Calendar (size d) → Log (size d)} (h : SoundOn (reduced d) g) :
    SoundOn d (liftLocations d g) := by
  constructor
  · intro s
    exact expandPlay_knows d (h.1 s) (h.2 s)
  · intro s r v
    exact (restored_spec zero (shortened_spec (h.2 s _ (grouped_nonnegative d v))).1).1

/-- The same additive gap pays for all depot labels on each individual seed.
    This is needed before averaging, including when the smaller OPT is zero. -/
theorem locations_cost {d : Data n} (zero : ZeroWork d)
    {g : Seed k → Calendar (size d) → Log (size d)} (h : SoundOn (reduced d) g)
    {r : Calendar n} (vr : Valid r) (s : Seed k) :
    spent d (liftLocations d g) r s ≤ spent (reduced d) g (grouped d r) s +
     (OPT d r - OPT (reduced d) (grouped d r)) := by
  have hg := h.2 s _ (grouped_nonnegative d vr)
  obtain ⟨hshort,le⟩ := shortened_spec hg
  have eq := (restored_spec zero hshort).2
  have old := log_finish_lower hg
  have a := depotDate_le d r
  have b := OPT_reduced_le d r
  unfold spent liftLocations expandPlay
  rw [eq]
  grind

theorem delta_mul {x y c : Rat} (h : x ≤ y) (l : 1 ≤ c) :
    c*x + (y-x) ≤ c*y := by
  have hz : 0 ≤ y-x := by grind
  have a := Rat.mul_le_mul_of_nonneg_right l hz
  rw [Rat.one_mul] at a
  have : c * (y-x) = c*y-c*x := by grind
  grind

theorem locations_each {d : Data n} (hz : ZeroWork d)
    {g : Seed k → Calendar (size d) → Log (size d)} (h : SoundOn (reduced d) g)
    {c : Rat} (hc : 1 ≤ c) (rate : BoundEach (reduced d) g c) :
    BoundEach d (liftLocations d g) c := by
  intro r v s
  apply Rat.le_trans (locations_cost hz h v s)
  apply Rat.le_trans _ (delta_mul (OPT_reduced_le d r) hc)
  exact Rat.add_le_add_right.mpr (rate _ (grouped_nonnegative d v) s)

theorem locations_mean {d : Data n} (hz : ZeroWork d)
    {g : Seed k → Calendar (size d) → Log (size d)} (h : SoundOn (reduced d) g)
    {c : Rat} (hc : 1 ≤ c) (rate : BoundMean (reduced d) g c) :
    BoundMean d (liftLocations d g) c := by
  intro r v
  apply Rat.le_trans (mean_mono (locations_cost hz h v))
  rw [mean_add,mean_constant]
  apply Rat.le_trans _ (delta_mul (OPT_reduced_le d r) hc)
  exact Rat.add_le_add_right.mpr (rate _ (grouped_nonnegative d v))

def trivialOn (k : Nat) {n : Nat} (_ : Data n) (_ : Seed k) (_ : Calendar n) : Log n := []

theorem empty_ok {d : Data n} (e : n=0) : SoundOn d (trivialOn k d) := by
  subst n
  exact ⟨fun _ _ _ _ _ _ _ => rfl,
          fun _ _ _ => ⟨trivial,rfl,by change List.Perm [] (List.finRange 0);simp⟩⟩

theorem empty_each {d : Data n} (e : n=0) (c : Rat) :
    BoundEach d (trivialOn k d) c := by
  subst n
  intro r _ _
  rw [empty_completion]
  change 0 ≤ c*0
  grind

theorem each_mean {d : Data n} {f : Seed k → Calendar n → Log n}
    {c : Rat} (h : BoundEach d f c) : BoundMean d f c :=
  fun r v => mean_bounded (h r v)

def nonemptyOr (p : Policy k) : Policy k :=
  fun {n} d => if n=0 then trivialOn k d else p d
def mergePolicy (p : Policy k) : Policy k :=
  fun d => liftLocations d (nonemptyOr p (reduced d))
def normalized (p : Policy k) : Policy k := liftPolicy (mergePolicy p)

def CoreD (p : Policy 0) : Prop :=
  ∀ {n} (d : Data n), 0 < n → Strict d → ZeroWork d →
    SoundOn d (p d) ∧ BoundEach d (p d) (219/100)

def CoreR (p : Policy 256) : Prop :=
  ∀ {n} (d : Data n), 0 < n → Strict d → ZeroWork d →
    SoundOn d (p d) ∧ BoundMean d (p d) (213/100)

theorem reduce_D (p : Policy 0) (h : CoreD p) : PointwiseTarget (normalized p) := by
  apply transfer_D
  intro n d hz
  have inner : SoundOn (reduced d) (nonemptyOr p (reduced d)) ∧
      BoundEach (reduced d) (nonemptyOr p (reduced d)) (219/100) := by
    unfold nonemptyOr
    split
    · rename_i l;exact ⟨empty_ok l,empty_each l _⟩
    · exact h _ (by omega) (reduced_strict d) (fun _ => rfl)
  exact ⟨locations_ok hz inner.1,locations_each hz inner.1 (by grind) inner.2⟩

theorem reduce_R (p : Policy 256) (h : CoreR p) : ExpectedTarget (normalized p) := by
  apply transfer_R
  intro n d hz
  have inner : SoundOn (reduced d) (nonemptyOr p (reduced d)) ∧
      BoundMean (reduced d) (nonemptyOr p (reduced d)) (213/100) := by
    unfold nonemptyOr
    split
    · rename_i l;exact ⟨empty_ok l,each_mean (empty_each l _)⟩
    · exact h _ (by omega) (reduced_strict d) (fun _ => rfl)
  exact ⟨locations_ok hz inner.1,locations_mean hz inner.1 (by grind) inner.2⟩

end OnlineRTSP
