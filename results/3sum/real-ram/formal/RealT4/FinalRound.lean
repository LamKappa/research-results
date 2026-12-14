import RealT4.RoundCompiler

noncomputable section
namespace RealT4.Random
open RealT4.Board RealT4.Probability

def finishOne (h : ℕ) (g : Grid) (t : Job) : ℕ → Job
  | 0 => t
  | k+1 => step h g 0 (finishOne h g t k)

def finishAll (h : ℕ) (g : Grid) (ts : List Job) (k : ℕ) :=
  ts.map (fun t => finishOne h g t k)
def complete (h : ℕ) (g : Grid) (ts : List Job) (tape : Tape) :=
  finishAll h g (beforeCleanup h g ts tape) (tailLength h g ts tape)
def outOne (h : ℕ) (g : Grid) (ts : List Job) (tape : Tape) (t : Job) :=
  finishOne h g (walk h g (tape.map number) t) (tailLength h g ts tape)

theorem complete_eq (h : ℕ) (g : Grid) (ts : List Job) (tape : Tape) :
    complete h g ts tape = ts.map (outOne h g ts tape) := by
  unfold complete finishAll beforeCleanup
  rw [List.map_map];rfl

variable {g : Grid} {h : ℕ} {t : Job} {ts : List Job}

theorem walk_refines (cap : area g < 2^h) (ht : legal g t) (l : List ℕ) :
    refines g t (walk h g l t) := by
  induction l with
  | nil => exact identity ht
  | cons z _ ih => exact trans ih (step_refines cap ih.2.2.1 z)

theorem finish_refines (cap : area g < 2^h) (ht : legal g t) (k : ℕ) :
    refines g t (finishOne h g t k) := by
  induction k with
  | zero => exact identity ht
  | succ _ ih => exact trans ih (step_refines cap ih.2.2.1 0)

theorem finish_size (cap : area g < 2^h) (t : Job) (k : ℕ) :
    mass g (finishOne h g t k) ≤ mass g t-k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [finishOne]
    exact le_trans (step_zero cap _) (by omega)

theorem finish_empty (cap : area g < 2^h) (ht : t∈ts) :
    mass g (finishOne h g t (cleanup g ts))=0 := by
  have s := finish_size cap t (cleanup g ts)
  by_cases he : 0 < mass g t
  · have hp : pending g ts = true := List.any_eq_true.mpr ⟨_,ht,decide_eq_true he⟩
    have hlim : mass g t ≤ area g := window_size g t.2
    rw [cleanup,ite_eq_left hp] at s ⊢
    omega
  · omega

/-- Every tape terminates, including an all-rejecting one. -/
theorem complete_one (cap : area g < 2^h) (ht : t ∈ ts) (ho : legal g t) (s : Tape) :
    let y := outOne h g ts s t
    refines g t y ∧ mass g y=0 ∧ (live g t → hit g y) := by
  let z := walk h g (s.map number) t
  have e := walk_refines cap ho (s.map number)
  have hmem : z ∈ beforeCleanup h g ts s := List.mem_map_of_mem ht
  have hv : mass g (outOne h g ts s t)=0 := finish_empty cap hmem
  have hr : refines g t (outOne h g ts s t) :=
    trans e (finish_refines cap e.2.2.1 _)
  refine ⟨hr,hv,?_⟩
  intro ha
  rcases hr.2.2.2 ha with hyes|⟨p,hp,_⟩
  · exact hyes.2
  · exact (Nat.ne_of_gt (List.length_pos_of_mem hp) hv).elim

theorem walk_jobs (cap : area g < 2^h) (ok : ∀ t ∈ ts, legal g t) (zs : List ℕ) :
    ∀ t ∈ ts.map (walk h g zs), legal g t := by
  intro a ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  exact (walk_refines cap (ok t ht) zs).2.2.1

theorem clean_jobs (cap : area g < 2^h) (ok : ∀ t ∈ ts, legal g t) (k : ℕ) :
    ∀ t ∈ finishAll h g ts k, legal g t := by
  intro a ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  exact (finish_refines cap (ok t ht) k).2.2.1

end RealT4.Random
