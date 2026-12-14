import RealT4.Pass

noncomputable section
namespace RealT4.Ordered
open RealT4.Machine

def stages (xs : Block) : ℕ → RunsList
  | 0 => xs.map (fun x => [x])
  | h+1 => pairUp (stages xs h)
def sorted (h : ℕ) (xs : Block) : Block := (stages xs h).flatten

theorem stage_perm (xs : Block) (h : ℕ) : (sorted h xs).Perm xs := by
  induction h with
  | zero =>
    unfold sorted
    induction xs <;> simp_all [stages]
  | succ h ih => exact (pair_perm _).trans ih

theorem stage_length (xs : Block) (h : ℕ) : (stages xs h).length ≤ xs.length := by
  induction h with
  | zero => simp [stages]
  | succ h ih => rw [stages,pair_length];omega

theorem stage_flat (xs : Block) (h : ℕ) : (stages xs h).flatten.length = xs.length :=
  (stage_perm xs h).length_eq

theorem stage_bound (xs : Block) (h r : ℕ) (hl : xs.length ≤ 2^h*r) :
    (stages xs h).length ≤ r := by
  induction h generalizing r with
  | zero => simpa [stages] using hl
  | succ h ih =>
    rw [stages,pair_length]
    rw [pow_succ, Nat.mul_assoc] at hl
    have := ih _ hl
    omega

theorem sorted_ok {xs : Block} {h : ℕ} (hl : xs.length ≤ 2^h) : ordered (sorted h xs) := by
  have ha : orderedAll (stages xs h) := by
    clear hl
    induction h with
    | zero =>
      intro a he
      rw [stages] at he
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
      exact List.pairwise_singleton _ _
    | succ h ih =>
      rw [stages]
      apply pair_sorted
      exact ih
  have hs := stage_bound xs h 1 (by simpa)
  unfold sorted
  generalize stages xs h = l at *
  cases l with
  | nil => exact List.Pairwise.nil
  | cons a l =>
    have he : l=[] := List.length_eq_zero_iff.mp (by simp at hs; simp [hs])
    subst l
    rw [List.flatten_singleton]
    exact ha _ (by simp)

theorem sorted_mono {xs : Block} {i j : ℕ}
    (h : ordered xs) (hi : i < xs.length) (hj : j < xs.length) (he : i ≤ j) :
    xs[i].1 ≤ xs[j].1 := by
  rcases lt_or_eq_of_le he with hl|rfl
  · exact of_decide_eq_true ((List.pairwise_iff_getElem.mp h) _ _ hi hj hl)
  · exact le_rfl

def sortP : Code (ℕ × Block) Block :=
  .seq (.bind (mapP (.gate (.cons R .nil)))
      (.loop (.fst L) R (.seq (.gate state) passP))) joinP

theorem sort_runs {M h : ℕ} (xs : Block) (hh : h ≤ M) :
    Runs M sortP (h,xs) (sorted h xs) (300+250*xs.length+h*(75+500*xs.length)) := by
  have first : Runs M (mapP (.gate (.cons R .nil))) (h,xs)
      (stages xs 0) (20+xs.length*(5+32)) :=
    map_runs (f:=fun x => [x]) xs (fun _ _ => .gate rfl (by simp [Gate.safe]) (by decide))
  apply Runs.seq (y:=stages xs h) (a:=50+40*xs.length+h*(75+500*xs.length))
    (b:=35+70*((stages xs h).length+(stages xs h).flatten.length))
  · apply Runs.bind (y:=stages xs 0) (a:=20+xs.length*(5+32)) (b:=10+h*(75+500*xs.length))
    · exact first
    · apply Runs.loop (stages xs) (fun _ => 72+500*xs.length)
      · rfl
      · exact hh
      · rfl
      · simp [Gate.safe]
      · simp [Gate.safe]
      · intro i _
        have hr := pass_runs (M:=M) (stages xs i)
        rw [stage_flat] at hr
        exact .seq (.gate rfl (by simp [Gate.safe]) (le_refl 3)) hr (by
          have := stage_length xs i
          omega)
      · simp [Gate.size, Nat.add_right_comm]
    · omega
  · exact join_runs _
  · rw [stage_flat]
    have := stage_length xs h
    omega

end RealT4.Ordered
