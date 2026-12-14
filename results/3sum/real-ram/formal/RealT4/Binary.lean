import RealT4.Sort

namespace RealT4.Search

/-- State of a lower-bound search. Test j means that rank j is in the prefix. -/
abbrev Cut := ℕ × ℕ
def middle (s : Cut) := (s.1+s.2)/2
def change (s : Cut) (b : Bool) : Cut :=
  if s.1 < s.2 then if b then (middle s+1,s.2) else (s.1,middle s) else s
def trace (n : ℕ) (test : ℕ → Bool) : ℕ → Cut
  | 0 => (0,n)
  | j+1 =>
    let s := trace n test j
    change s (test (middle s))

def Valid (n : ℕ) (s : Cut) := s.1 ≤ s.2 ∧ s.2 ≤ n

theorem next {n : ℕ} {s : Cut} (hs : Valid n s) (b : Bool) :
    Valid n (change s b) ∧ 2*((change s b).2-(change s b).1) ≤ s.2-s.1 := by
  unfold Valid at *
  cases b <;> simp [change,middle] <;> split <;> (try simp) <;> omega

theorem safe (n : ℕ) (test : ℕ → Bool) (j : ℕ) : Valid n (trace n test j) := by
  induction j with
  | zero => simp [trace,Valid]
  | succ j ih => exact (next ih _).1

theorem bound (n : ℕ) (test : ℕ → Bool) (j : ℕ) :
    2^j*((trace n test j).2-(trace n test j).1) ≤ n := by
  induction j with
  | zero => simp [trace]
  | succ j ih =>
    rw [pow_succ,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (next (safe n test j) _).2).trans ih

theorem closed {n h : ℕ} (hn : n < 2^h) (test : ℕ → Bool) :
    (trace n test h).1=(trace n test h).2 := by
  have hu := safe n test h
  have hd := bound n test h
  have h₀ := hu.1
  by_contra hne
  have hb := Nat.le_mul_of_pos_right (2^h)
    (show 0 < (trace n test h).2-(trace n test h).1 by omega)
  omega

theorem satisfies {n h : ℕ} (hn : n < 2^h) (test : ℕ → Bool) {p : ℕ} (hp : p ≤ n)
    (ht : ∀ j < n, test j = true ↔ j < p) :
    (trace n test h).1 = p := by
  have inv : ∀ j, (trace n test j).1 ≤ p ∧ p ≤ (trace n test j).2 := by
    intro j
    induction j with
    | zero => simp [trace,hp]
    | succ j ih =>
      let s := trace n test j
      have hmid : s.2 ≤ n := (safe n test j).2
      change s.1 ≤ p ∧ p ≤ s.2 at ih
      change (change s (test (middle s))).1 ≤ p ∧ p ≤ (change s (test (middle s))).2
      by_cases he : s.1 < s.2
      · have hm : middle s < n := by unfold middle;omega
        have ht' := ht _ hm
        simp only [change,ite_eq_left he]
        split <;> rename_i e
        · exact ⟨ht'.mp e,ih.2⟩
        · exact ⟨ih.1,le_of_not_gt (mt ht'.mpr e)⟩
      · simpa [change,he] using ih
  have := inv h
  have := closed hn test
  omega

end RealT4.Search

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Search

variable {I X : Type} [Fmt X] {C : Context I X} {n d : I → ℕ}

def traceOK (f : Eval C n) (test : I → ℕ → Bool) (d : I → ℕ) :
    StateOK C d (fun i => trace (n i) (test i)) where
  k := C.w+1+f.k
  safe := by
    intro i j _
    have hs := Search.safe (n i) (test i) j
    exact ⟨hs.1.trans (hs.2.trans (f.short i)),hs.2.trans (f.short i)⟩

def Eval.mid {z : I → Cut} (f : Eval C z) : Eval C (fun i => middle (z i)) :=
  (f.left.add f.right).div (C.const 2)

def Eval.bisect {z : I → Cut} {b : I → Bool} (f : Eval C z) (g : Eval C b) :
    Eval C (fun i => Search.change (z i) (b i)) := by
  let cond := f.left.lt f.right
  let go := (f.mid.add (C.const 1)).both f.right
  let no := f.left.both f.mid
  exact (cond.branch (g.branch go no) f).change (fun i => by simp [Search.change])

def Eval.search (f : Eval C n) (h : Eval C d) (cost : Tiny C d)
    (test : I → ℕ → Bool)
    (step : Eval (h.rounds (traceOK f test d) C.vol)
      (fun p => test p.val.1 (middle (trace (n p.val.1) (test p.val.1) p.val.2)))) :
    Eval C (fun i => (trace (n i) (test i) (d i)).1) := by
  let s := traceOK f test d
  let c := h.rounds s C.vol
  have update : Eval c (fun p => trace (n p.val.1) (test p.val.1) (p.val.2+1)) :=
    (c.use.right.right.bisect step)
  exact (h.repeatAll _ s ((C.const 0).both f) cost update).left

end RealT4.Circuit
