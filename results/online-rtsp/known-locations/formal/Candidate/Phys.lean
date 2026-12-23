import Candidate.Basic

/-! Travel and service semantics. Location labels may coincide. The only
    operation that discharges a job is a whole service at its label. -/
namespace OnlineRTSP

variable {n : Nat}

structure Pose (n : Nat) where
  site : Site n
  now : Rat
  deriving DecidableEq

def start (n : Nat) : Pose n := ⟨none, 0⟩

inductive Step (n : Nat)
  | move (to : Site n)
  | wait (untilTime : Rat)
  | serve (job : Fin n)
  deriving DecidableEq

abbrev Path (n : Nat) := List (Step n)

def next (d : Data n) (p : Pose n) : Step n → Pose n
  | .move y => ⟨y, p.now + d.dist p.site y⟩
  | .wait u => ⟨p.site,u⟩
  | .serve i => ⟨p.site,p.now + d.work i⟩

def allowed (r : Calendar n) (p : Pose n) : Step n → Prop
  | .move _ => True
  | .wait u => p.now ≤ u
  | .serve i => p.site = some i ∧ r i ≤ p.now

def arrive (d : Data n) (p : Pose n) (xs : Path n) : Pose n :=
  xs.foldl (next d) p

def ran (d : Data n) (r : Calendar n) (p : Pose n) : Path n → Prop
  | [] => True
  | a :: as => allowed r p a ∧ ran d r (next d p a) as

def jobs : Path n → List (Fin n)
  | [] => []
  | .serve i :: as => i :: jobs as
  | .move _ :: as => jobs as
  | .wait _ :: as => jobs as

def Full (xs : List (Fin n)) : Prop := xs.Perm (List.finRange n)
def Feasible (d : Data n) (r : Calendar n) (xs : Path n) : Prop :=
  ran d r (start n) xs ∧ (arrive d (start n) xs).site = none ∧ Full (jobs xs)

def elapsed (d : Data n) (xs : Path n) : Rat := (arrive d (start n) xs).now

theorem Full.cover {xs : List (Fin n)} (h : Full xs) (i : Fin n) : i ∈ xs :=
  h.mem_iff.mpr (List.mem_finRange i)

theorem Full.once {xs : List (Fin n)} (h : Full xs) : xs.Nodup :=
  h.symm.nodup (List.nodup_finRange _)

@[simp] theorem arrive_nil (d : Data n) (p : Pose n) : arrive d p [] = p := rfl
@[simp] theorem arrive_cons (d : Data n) (p : Pose n) (u : Step n) (xs : Path n) :
    arrive d p (u :: xs) = arrive d (next d p u) xs := rfl

theorem arrive_append (d : Data n) (p : Pose n) (xs ys : Path n) :
    arrive d p (xs ++ ys) = arrive d (arrive d p xs) ys := List.foldl_append

theorem jobs_append (xs ys : Path n) : jobs (xs ++ ys) = jobs xs ++ jobs ys := by
  induction xs with
  | nil => rfl
  | cons u xs ih => cases u <;> simp [jobs,ih]

theorem ran_append (d : Data n) (r : Calendar n) (p : Pose n) (xs ys : Path n) :
    ran d r p (xs ++ ys) ↔ ran d r p xs ∧ ran d r (arrive d p xs) ys := by
  induction xs generalizing p with
  | nil => simp [ran]
  | cons u xs ih => simp [ran,ih,and_assoc]

theorem step_lb {d : Data n} {r : Calendar n} {p : Pose n} {a : Step n}
    (h : allowed r p a) :
    p.now + d.dist p.site (next d p a).site ≤ (next d p a).now := by
  cases a with
  | move y => simp only [next]; grind
  | wait t => simp only [allowed,next,d.diag] at *;grind
  | serve i =>
    have hw := d.work_nonneg i
    simp only [next,d.diag];grind

theorem ran_lower {d : Data n} {r : Calendar n} {p : Pose n} {xs : Path n}
    (h : ran d r p xs) :
    p.now + d.dist p.site (arrive d p xs).site ≤ (arrive d p xs).now := by
  induction xs generalizing p with
  | nil => simp only [arrive_nil,d.diag]; grind
  | cons a as ih =>
    obtain ⟨ok,rest⟩ := h
    have h₁ := step_lb (d:=d) ok
    have h₂ := ih rest
    have h₃ := d.tri p.site (next d p a).site (arrive d (next d p a) as).site
    rw [arrive_cons]
    grind

theorem finish_dom {d : Data n} {r : Calendar n} {p : Pose n} {xs : Path n}
    (h : ran d r p xs) (hh : (arrive d p xs).site = none)
    (x : Site n) (t : Rat) (hb : t + d.dist x p.site ≤ p.now) :
    finish d r x t (jobs xs) ≤ (arrive d p xs).now := by
  induction xs generalizing p x t with
  | nil =>
    simp only [arrive_nil] at *
    rw [jobs,finish,←hh]
    exact hb
  | cons a as ih =>
    obtain ⟨ok,rest⟩ := h
    rw [arrive_cons] at hh ⊢
    cases a with
    | move y =>
      rw [jobs]
      apply ih rest hh
      have := d.tri x p.site y
      simp only [next];grind
    | wait u =>
      rw [jobs]
      apply ih rest hh
      change p.now ≤ u at ok
      simp only [next];grind
    | serve i =>
      rw [jobs,finish]
      apply ih rest hh
      obtain ⟨atJob,released⟩ := ok
      simp only [next,atJob,d.diag,Rat.max_def] at *
      grind

theorem direct_le {d : Data n} {r : Calendar n} {xs : Path n}
    (h : Feasible d r xs) : finish d r none 0 (jobs xs) ≤ elapsed d xs := by
  apply finish_dom h.1 h.2.1
  simp only [start,d.diag];grind

def direct (d : Data n) (r : Calendar n) (x : Site n) (t : Rat) :
    List (Fin n) → Path n
  | [] => [.move none]
  | i :: is =>
    let a := max (t + d.dist x (some i)) (r i)
    .move (some i) :: .wait a :: .serve i :: direct d r (some i) (a + d.work i) is

theorem direct_spec (d : Data n) (r : Calendar n) (x : Site n) (t : Rat)
    (xs : List (Fin n)) :
    ran d r ⟨x,t⟩ (direct d r x t xs) ∧ jobs (direct d r x t xs) = xs ∧
    arrive d ⟨x,t⟩ (direct d r x t xs) = ⟨none,finish d r x t xs⟩ := by
  induction xs generalizing x t with
  | nil => simp [direct,ran,allowed,next,finish,jobs]
  | cons i is ih =>
    have h := ih (some i) (max (t+d.dist x (some i)) (r i)+d.work i)
    simp only [direct,ran,allowed,next,jobs,finish,arrive_cons]
    exact ⟨⟨trivial,by grind,⟨trivial,by grind⟩,h.1⟩, congrArg (List.cons i) h.2.1, h.2.2⟩

theorem direct_feasible (d : Data n) (r : Calendar n) {xs : List (Fin n)}
    (h : Full xs) :
    Feasible d r (direct d r none 0 xs) ∧
    elapsed d (direct d r none 0 xs) = finish d r none 0 xs := by
  obtain ⟨p,q,w⟩ := direct_spec d r none 0 xs
  unfold Feasible elapsed start
  rw [q,w]
  exact ⟨⟨p,rfl,h⟩,rfl⟩

end OnlineRTSP
