import Candidate.OnlineDrive
namespace OnlineRTSP.Drive
open Network
variable {V : Type} {d : Space V} {r r' : V → Rat} {o x y z : V}
    {t u v w h : Rat} {s a b c : Script V} {l m : List V}


def finishAt (d : Space V) (r : V → Rat) (o : V) : V → Rat → List V → Rat × Script V
  | x,t,[] => (t+d.d x o,[go t o])
  | x,t,y::l =>
    let b := max (t+d.d x y) (r y)
    let z := finishAt d r o y b l
    (z.1,go t y::doJob b y::z.2)

theorem visited_end (d : Space V) (r : V → Rat) (o x : V) (t : Rat) (l : List V) :
    done (finishAt d r o x t l).2=l := by
  induction l generalizing x t with
  | nil => rfl
  | cons y l ih => exact congrArg (List.cons y) (ih ..)

theorem end_runs (d : Space V) (r : V → Rat) (o x : V) (t : Rat) (l : List V) :
    Runs d r x t (finishAt d r o x t l).2 o (finishAt d r o x t l).1 := by
  induction l generalizing x t with
  | nil => exact move _ _ _ _ _
  | cons y l ih =>
    let b := max (t+d.d x y) (r y)
    have q := (serve d (show r y ≤ b by unfold b;grind)).thenRun (ih y b)
    exact (move d r x y t).thenRun (q.starts (by unfold b;grind))

theorem end_limit (d : Space V) (o x : V) (t : Rat) (last : ∀ i ∈ l, r i ≤ h) :
    (finishAt d r o x t l).1 ≤ max t h+via d x o l := by
  induction l generalizing x t with
  | nil => rw [via_nil];exact Rat.add_le_add_right.mpr (by grind : t ≤ max t h)
  | cons y l ih =>
    have z := ih y (max (t+d.d x y) (r y)) (fun _ m => last _ (.tail _ m))
    have := last _ (.head _);have := d.pos x y
    rw [via_step]
    exact Rat.le_trans z (by grind)

theorem See.equal (p : See r r' h) (m : r x ≤ h) : r x=r' x := by
  have le := (p x _ m).mp Rat.le_refl
  exact Rat.le_antisymm ((p x _ (Rat.le_trans le m)).mpr Rat.le_refl) le

theorem end_known (d : Space V) (o x : V) (t : Rat) (l : List V) :
    Online (fun r => (finishAt d r o x t l).2) := by
  intro r r' h eq
  induction l generalizing x t with
  | nil => rfl
  | cons y l ih =>
    let u := t+d.d x y
    by_cases early : r y ≤ h
    · dsimp only [finishAt];rw [eq.equal early]
      exact through_attach [go t y,doJob (max u (r' y)) y] (ih _ _)
    · have late : ¬r' y ≤ h := fun k => early ((eq _ _ Rat.le_refl).mpr k)
      have z : ¬max (t+d.d x y) (r y) ≤ h := by grind
      have w : ¬max (t+d.d x y) (r' y) ≤ h := by grind
      dsimp only [finishAt]
      apply through_attach [go t y]
      simp [throughTime,List.takeWhile,doJob,z,w]
end OnlineRTSP.Drive
