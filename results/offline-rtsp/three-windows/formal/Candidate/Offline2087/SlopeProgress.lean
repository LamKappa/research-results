import Candidate.Offline2087.SlopeBracket

namespace Offline2087.Parametric
open OnlineRTSP
variable {run : Nat → Reply} {n N l r : Nat} {s : Range}
theorem Program.narrow (a : Program run n) (v : Valid run N s) :
    Valid run N (jump run s) ∧
      (small (jump run s)=false → priority s < priority (jump run s)) := by
  obtain ⟨u,p,t,b,c⟩ := v
  rw [jump]
  split
  · next k => exact ⟨⟨u,p,t,b,c⟩,by grind⟩
  let i := s.1.1
  let j := s.2.1
  have h : s=interval run i j := u
  have x : (run i).1=false := (Valid.endpoints (run:=run) (N:=N) ⟨u,p,t,b,c⟩).1
  have y : (run j).1=true := (Valid.endpoints (run:=run) (N:=N) ⟨u,p,t,b,c⟩).2
  have lim : j≤N := t
  have cross := a.crossing p x y
  let k := left (interval run i j)
  let m := right (interval run i j)
  have lk : i≤k := cross.1
  have km : k+1=m := cross.2.1
  have mj : m≤j := cross.2.2.1
  rw [h]
  change Valid run N (keep (interval run i j) (packet run k) (packet run m)) ∧ _
  by_cases pos : (run k).1=true
  · have ne : i≠k := by intro q;rw [q] at x;exact Bool.false_ne_true (x.symm.trans pos)
    have z : keep (interval run i j) (packet run k) (packet run m)=interval run i k :=
      ite_eq_left pos
    rw [z]
    exact ⟨interval_ok (by omega) (by omega) x pos,fun _ => cross.2.2.2.1⟩
  · have low : (run k).1=false := by grind
    by_cases high : (run m).1=true
    · have z : keep (interval run i j) (packet run k) (packet run m)=interval run k m := by
        unfold keep packet;rw [ite_eq_right pos,ite_eq_left high];rfl
      rw [z]
      exact ⟨interval_ok (by omega) (by omega) low high,
        fun h => by change decide (m≤k+1)=false at h;grind⟩
    · have ne : m≠j := by intro q;rw [q] at high;exact high y
      have z : keep (interval run i j) (packet run k) (packet run m)=interval run m j := by
        unfold keep packet;rw [ite_eq_right pos,ite_eq_right high];rfl
      rw [z]
      exact ⟨interval_ok (by omega) lim (by grind) y,fun _ => cross.2.2.2.2⟩

def start (run : Nat → Reply) (N : Nat) := interval run 0 N
def advance (run : Nat → Reply) (N k : Nat) := Bit.repeatN (jump run) (start run N) k

theorem Program.maintains (a : Program run n)
    (lo : (run 0).1=false) (hi : (run N).1=true) (k : Nat) :
    Valid run N (advance run N k) ∧
    (small (advance run N k)=false → k≤priority (advance run N k)) := by
  induction k with
  | zero =>
    have p : 0<N := by by_cases z : N=0;subst N;grind;omega
    exact ⟨interval_ok p (Nat.le_refl _) lo hi,fun _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨p,b⟩ := a.narrow ih.1
    refine ⟨p,fun h => ?_⟩
    have q : small (advance run N k)=false := by
      by_cases d : small (advance run N k)=true
      · change small (jump run (advance run N k))=false at h
        rw [jump,ite_eq_left d,d] at h;contradiction
      · grind
    exact Nat.lt_of_le_of_lt (ih.2 q) (b h)

/-- The proof only uses a bound on the number of tests in one trace.
The two endpoint decisions may fluctuate arbitrarily as a function of price. -/
theorem Program.result (a : Program run n)
    (lo : (run 0).1=false) (hi : (run N).1=true) :
    let z := advance run N (n+1)
    z.1.1+1=z.2.1 ∧ z.2.1≤N ∧ (run z.1.1).1=false ∧ (run z.2.1).1=true := by
  let z := advance run N (n+1)
  obtain ⟨v,k⟩ := a.maintains lo hi (n+1)
  have x : z.1.1<z.2.1 := v.2.1
  have y : z.2.1≤z.1.1+1 := by
    by_cases e : z.2.1≤z.1.1+1
    · exact e
    have p : n+1≤priority z := k (decide_eq_false e)
    have b : priority z≤n := by
      have m : z=interval run z.1.1 z.2.1 := v.1
      rw [m];exact Nat.le_trans (limit ..) (a.size _)
    omega
  exact ⟨show z.1.1+1=z.2.1 by omega,v.2.2.1,v.endpoints⟩

/-- A query is an ordinary full growth at one parameter. Both
retained endpoints contain their replies. No prize query is needed
to compute an affine sign boundary. -/
def requests (s : Range) := if small s then [] else [left s,right s]
def consume (s : Range) : List Record → Range
  | [a,b] => keep s a b
  | _ => s
theorem two_calls (run : Nat → Reply) (s : Range) :
    (requests s).length≤2 ∧ jump run s=consume s ((requests s).map (packet run)) := by
  unfold requests jump
  split <;> exact ⟨by simp,rfl⟩

def queries (run : Nat → Reply) (N : Nat) : Nat → List Nat
  | 0 => [0,N]
  | k+1 => queries run N k ++ requests (advance run N k)
theorem total_calls (run : Nat → Reply) (N k : Nat) :
    (queries run N k).length ≤ 2+2*k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [queries,List.length_append]
    have := (two_calls run (advance run N k)).1;omega
end Offline2087.Parametric
