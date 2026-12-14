import RealT4.RandomThree

/-!
The public bound n is a short integer. The fixed header routine computes H,R.
The randomized program reads R blocks of H fair bits in a fixed order. Thus a
complete tape is a leaf of a complete binary tree. This representation also
gives a deterministic upper bound on the number of bits requested.
-/
noncomputable section
namespace RealT4.Schedule
open RealT4.Machine RealT4.Scale RealT4.Probability
open RealT4.Machine.Phys

def H (n : ℕ) := height (Scale.scale n)
def R (n : ℕ) := Random.rounds (H n)
def choices (n : ℕ) := tapes (H n) (R n)
def nBits (n : ℕ) := H n * R n

theorem H_bound (n : ℕ) : H n ≤ n+7 := by
  have := height_short n
  have := Nat.log2_le_self n
  unfold bits at *
  unfold H;omega

theorem H_two (n : ℕ) : 2 ≤ H n := by
  have := scale_pos n
  unfold H height;omega

theorem paths_size (n : ℕ) : (choices n).length = 2^nBits n := by
  rw [choices,tapes_length,nBits,pow_mul]

theorem paths_unique (n : ℕ) : (choices n).Nodup := tapes_nd _ _
theorem all_paths {n : ℕ} {s : Random.Tape} :
    s ∈ choices n ↔ s.length=R n ∧ ∀ w ∈ s, w.length=H n := tapes_mem

def hGate : Gate ℕ ℕ :=
  .nat .add (.nat .mul (.lit 6) (.nat .add (.nat .div .arg (.lit 6)) (.lit 1))) (.lit 1)

def program : Code ℕ (ℕ × ℕ) :=
  .seq (.seq (.gate (.pair (.nat .add .arg (.lit 1)) .arg)) logP)
    (.seq (.gate hGate) (.gate (.pair .arg (.nat .mul (.lit 64) .arg))))

def limit (n : ℕ) := 512*(n+1)
def allowance (n : ℕ) := 100+60*n

theorem schedule_runs (n : ℕ) :
    Runs (limit n) program n (H n,R n) (allowance n) := by
  have hh := H_bound n
  have hl := Nat.log2_le_self n
  have hv := scale_le n
  apply Runs.seq (y:=n.log2) (a:=80+60*n) (b:=19)
  · apply Runs.seq (y:=(n+1,n)) (a:=7) (b:=12+(n+1)*60)
    · refine .gate rfl ?_ (by decide)
      simp only [Gate.safe,Gate.val,Arith.act,true_and,and_true]
      unfold limit
      exact ⟨by omega,show n+1 ≤ _ by omega⟩
    · exact logP_runs (by unfold limit;omega) (by unfold limit;omega)
        (by unfold limit;omega) (Nat.lt_two_pow_self.trans_le (by rw [pow_succ];omega))
    · omega
  · apply Runs.seq (y:=H n) (a:=11) (b:=7)
    · refine .gate rfl ?_ (by decide)
      simp only [hGate,Gate.safe,Gate.val,Arith.act,true_and]
      change (6 ≤ limit n ∧ ((6 ≤ limit n ∧ n.log2/6 ≤ limit n) ∧ 1 ≤ limit n ∧
        Scale.scale n ≤ limit n) ∧ 6*Scale.scale n ≤ limit n) ∧ 1 ≤ limit n ∧ H n ≤ limit n
      unfold limit;omega
    · refine .gate rfl ?_ (by decide)
      simp only [Gate.safe,Gate.val,Arith.act,true_and]
      exact ⟨by unfold limit;omega,show 64*H n ≤ limit n by unfold limit;omega⟩
    · omega
  · unfold allowance;omega

def header (n : ℕ) := Phys.start program n
def heightOut (n : ℕ) := valN (header n).heap (first (header n).heap (header n).ptr)
def countOut (n : ℕ) := valN (header n).heap (second (header n).heap (header n).ptr)

theorem header_ok (n : ℕ) :
    Done (limit n) Heap.empty (header n) (.pair (.nat (H n)) (.nat (R n))) (1+allowance n) :=
  Phys.from_empty (schedule_runs n) (show n ≤ limit n by unfold limit;omega)
theorem height_eq (n : ℕ) : heightOut n=H n :=
  val_nat (first_at (header_ok n).resultAt)
theorem count_eq (n : ℕ) : countOut n=R n :=
  val_nat (second_at (header_ok n).resultAt)

def plans (n : ℕ) := tapes (heightOut n) (countOut n)
theorem plans_eq (n : ℕ) : plans n=choices n := by rw [plans,height_eq,count_eq];rfl

/-- Cost for the schedule and two bounded nested loops generating its bits.
Allocation, reading, and subsequent decoding of all bits are charged separately
by the physical interpreter. -/
def prepareCost (n : ℕ) :=
  (header n).cost + 8*(heightOut n+1)*(countOut n+1)

theorem bits_paid (n : ℕ) : nBits n ≤ prepareCost n := by
  rw [nBits,prepareCost,height_eq,count_eq]
  nlinarith

end RealT4.Schedule
