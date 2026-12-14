import ST.Observation
namespace ST
open Deal Local

noncomputable section

def track (s : ℕ) : ℕ → List ℝ → List Obs
  | _,[] => []
  | h,a::l => ⟨h,s,a⟩ :: track s (h+1) l

def run : List ℝ → (ℕ → ℝ) → ℝ
  | [],_ => 0
  | a::l,p => p 0*a + run l (fun n => p (n+1))

theorem run_add (l : List ℝ) (p q : ℕ → ℝ) :
    run l (fun i => p i + q i) = run l p + run l q := by
  induction l generalizing p q with
  | nil => simp [run]
  | cons a l ih =>
    simp only [run]
    rw [ih (fun n => p (n+1)) (fun n => q (n+1))]
    ring
theorem run_sub (l : List ℝ) (p q : ℕ → ℝ) :
    run l (fun i => p i - q i) = run l p - run l q := by
  induction l generalizing p q with
  | nil => simp [run]
  | cons a l ih =>
    simp only [run]
    rw [ih (fun n => p (n+1)) (fun n => q (n+1))]
    ring
theorem run_zero (l : List ℝ) : run l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [run,ih]

theorem run_scale (l : List ℝ) (x : ℝ) (p : ℕ → ℝ) :
    run l (fun i => x*p i) = x*run l p := by
  induction l generalizing p with
  | nil => simp [run]
  | cons a l ih =>
    simp only [run]
    rw [ih (fun n => p (n+1))]
    ring

theorem value_track (s h : ℕ) (l) (f : Form) :
    value (track s h l) f = run l (fun n => (f (n+h) s : ℝ)) := by
  induction l generalizing h with
  | nil => rfl
  | cons a l ih =>
    rw [run,track,value_cons,ih,Nat.zero_add]
    simp only [Nat.add_assoc,Nat.add_comm 1]

structure Wing where
  price : ℝ
  on : List ℝ
  off : List ℝ

structure Fan where
  left : Wing
  right : Wing

def Wing.rows (b : Wing) (s : ℕ) :=
  ⟨1,s,b.price⟩ :: (track s 2 b.on ++ track (s+2) 2 b.off)
def Fan.rows (w : Fan) := w.left.rows 0 ++ w.right.rows 1
def Wing.flip (b : Wing) := Wing.mk b.price b.off b.on
def Wing.swap (b : Wing) (x : ℕ) := if x=0 then b else b.flip

def Fan.orient (w : Fan) (i : ℕ) :=
  if side i = 0 then Fan.mk (w.left.swap (i/2%2)) (w.right.swap (i%2))
  else Fan.mk (w.right.swap (i/2%2)) (w.left.swap (i%2))

theorem value_wing (b : Wing) (s) (f : Form) :
    value (b.rows s) f = (f 1 s:ℝ)*b.price +
      (run b.on (fun n => (f (n+2) s:ℝ)) + run b.off (fun n => (f (n+2) (s+2):ℝ))) := by
  rw [Wing.rows,value_cons,value_append,value_track,value_track]

theorem value_fan (w : Fan) (f : Form) :
    value w.rows f =
      ((f 1 0:ℝ)*w.left.price +
        (run w.left.on (fun n => (f (n+2) 0:ℝ)) + run w.left.off (fun n => (f (n+2) 2:ℝ)))) +
      ((f 1 1:ℝ)*w.right.price +
        (run w.right.on (fun n => (f (n+2) 1:ℝ)) + run w.right.off (fun n => (f (n+2) 3:ℝ)))) := by
  rw [Fan.rows,value_append,value_wing,value_wing]

theorem track_sane {s h} (hs : s<4) (hh : 2≤h) {l : List ℝ} (p : ∀ a ∈ l, 0≤a) :
    Sane (track s h l) := by
  induction l generalizing h with
  | nil => simp [Sane,track]
  | cons a l ih =>
    rw [track]
    intro e he
    rcases List.mem_cons.mp he with rfl|z
    · exact ⟨by dsimp;omega,by change s<slotCount h;rw [slotCount,ite_eq_right (by omega)];exact hs,
        p a List.mem_cons_self⟩
    exact ih (by omega) (fun b hb => p b (List.mem_cons_of_mem a hb)) _ z

def Wing.Good (b : Wing) :=
  0 ≤ b.price ∧ (∀ a ∈ b.on, 0≤a) ∧ (∀ a ∈ b.off, 0≤a)

def Fan.Good (w : Fan) := w.left.Good ∧ w.right.Good

theorem Wing.sane {b : Wing} (g : b.Good) {s : ℕ} (hs : s<2) : Sane (b.rows s) := by
  intro e he
  rw [rows,List.mem_cons,List.mem_append] at he
  rcases he with rfl|he|he
  · exact ⟨le_rfl,hs,g.1⟩
  · exact track_sane (by omega) le_rfl g.2.1 _ he
  exact track_sane (by omega) le_rfl g.2.2 _ he

theorem Fan.sane {w : Fan} (g : w.Good) : Sane w.rows := by
  intro e he
  rcases List.mem_append.mp he with h|h
  · exact Wing.sane g.1 (by decide : 0<2) _ h
  exact Wing.sane g.2 (by decide : 1<2) _ h

def twist (i : ℕ) (f : Form) : Form := fun h s => f h (remap i h s)

theorem twist_value (w : Fan) (f : Form) (i : ℕ) (hi : i < 8) :
    value (w.orient i).rows f = value w.rows (twist i f) := by
  have step (u i : ℕ) (n) : twist i f (n+2) u = f (n+2) (arm i u) := by
    simp only [twist,remap,ite_eq_right (show n+2 ≠ 1 by omega)]
  have head (u i : ℕ) : twist i f 1 u = f 1 (first i u) := rfl
  rw [value_fan,value_fan]
  simp only [step,head]
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [Fan.orient,Wing.swap,Wing.flip,arm,first,other,fstArm,sndArm,side] <;> ring

end
end ST
