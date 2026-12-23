import Candidate.SafeQuadratic
namespace OnlineRTSP.Listing
open Deterministic
variable {f g : Poly2} {p h u v a b X z k : Rat} {i : Nat}
    {l : List (Rat × Rat)} {m : Model}


def lowerCoeff (i : Nat) := (row i).price + if i=5 then s1+s2 else 0

def tested (i : Nat) (a : Rat × Rat) :=
  let f := row i
  clear a.1 a.2 f.pieces && safe (diff (atPoint f a.1) (basic (lowerCoeff i))) a.1 a.2

def dominates (a : Rat × Rat) :=
  safe (diff (atPoint (row 5) a.1) (atPoint (row 0) a.1)) a.1 a.2

def chargeOK (i : Nat) :=
  decide (0 ≤ (row i).price ∧ (row i).price ≤ 2) && cuts.all (tested i)

theorem low0 : chargeOK 0=true := by decide +kernel
theorem low1 : chargeOK 1=true := by decide +kernel
theorem low2 : chargeOK 2=true := by decide +kernel
theorem low3 : chargeOK 3=true := by decide +kernel
theorem low4 : chargeOK 4=true := by decide +kernel
theorem low5 : chargeOK 5=true := by decide +kernel
theorem low6 : chargeOK 6=true := by decide +kernel
theorem dom : cuts.all dominates=true := by decide +kernel
theorem surcharge : 0 ≤ s1 ∧ 0 ≤ s2 ∧ s1+s2 ≤ 1 := by decide +kernel

theorem all_checked (i : Nat) : chargeOK i=true := by
  match i with
  | 0 => exact low0
  | 1 => exact low1
  | 2 => exact low2
  | 3 => exact low3
  | 4 => exact low4
  | 5 => exact low5
  | Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ _))))) => exact low6

theorem interval (nn : 0 ≤ p) (hi : p ≤ 1/2) : ∃ z ∈ cuts, z.1 ≤ p ∧ p ≤ z.2 := by
  by_cases a : p ≤ 140/1000
  · exact ⟨_,.head _,nn,a⟩
  by_cases b : p ≤ 210/1000
  · exact ⟨(140/1000,210/1000),by decide +kernel,by dsimp only;grind,b⟩
  by_cases c : p ≤ 270/1000
  · exact ⟨(210/1000,270/1000),by decide +kernel,by dsimp only;grind,c⟩
  by_cases d : p ≤ 325/1000
  · exact ⟨(270/1000,325/1000),by decide +kernel,by dsimp only;grind,d⟩
  by_cases e : p ≤ 400/1000
  · exact ⟨(325/1000,400/1000),by decide +kernel,by dsimp only;grind,e⟩
  exact ⟨(400/1000,1/2),by decide +kernel,by dsimp only;grind,hi⟩

theorem coefficient (i : Nat) : 0 ≤ (row i).price ∧ (row i).price ≤ 2 := by
  have k := all_checked i;rw [chargeOK,Bool.and_eq_true,decide_eq_true_eq] at k;exact k.1

theorem on_piece (i : Nat) {s : Rat × Rat} (m : s ∈ cuts) :
    clear s.1 s.2 (row i).pieces=true ∧
      safe (diff (atPoint (row i) s.1) (basic (lowerCoeff i))) s.1 s.2=true := by
  have k := all_checked i;rw [chargeOK,Bool.and_eq_true,List.all_eq_true] at k
  have t := k.2 _ m;simpa only [tested,Bool.and_eq_true] using t

theorem floor (i : Nat) (nn : 0 ≤ p) (hi : p ≤ 1/2) :
    lowerCoeff i*sq p ≤ flat (row i) p := by
  obtain ⟨s,m,a,b⟩ := interval nn hi
  obtain ⟨h,k⟩ := on_piece i m
  have e := safe_all k a b
  rw [diff_eq,basic_eq,←atPoint_eq h a b] at e;grind

theorem transmit (nn : 0 ≤ p) (hi : p ≤ 1/2) :
    flat (row 0) p ≤ flat (row 5) p := by
  obtain ⟨s,m,a,b⟩ := interval nn hi
  have h := safe_all (f:=diff (atPoint (row 5) s.1) (atPoint (row 0) s.1))
    (List.all_eq_true.mp dom _ m) a b
  rw [diff_eq,←atPoint_eq (on_piece 0 m).1 a b,←atPoint_eq (on_piece 5 m).1 a b] at h
  grind

end OnlineRTSP.Listing
