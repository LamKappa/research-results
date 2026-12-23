import StaticCore.OddGate
namespace OnlineRTSP.Join
open Network Polytope

variable {V E : Type} [DecidableEq E]

def decision (check : Detector V E) (p : Instance V E) (w : E → Nat) (B : Nat) :
    List E → Bool
  | [] => (check p [] zero).isNone
  | i::l => (solve (i::l) (radius (i::l) w) 2 (query check (i::l) p w B i)).isSome

variable {p : Instance V E} {l : List E} {w : E → Nat} {B : Nat}
    {check : Detector V E}

omit [DecidableEq E] in
theorem solved_empty {s : Mask E} (t : Solves p [] s) : Feasible p [] zero := by
  refine ⟨by simp,?_⟩
  intro c o
  have v : false=rhs p c := t c
  rw [o] at v;contradiction

theorem empty_decision (test : Detects check) :
    decision check p w B []=true ↔ BoundedJoin p [] w B := by
  have u := test p [] zero (by simp)
  rw [decision]
  cases d : check p [] zero with
  | none =>
    rw [d] at u
    obtain ⟨f,s,_⟩ := solve_empty u (cents w)
    exact ⟨fun _ => ⟨f,s,Nat.zero_le _⟩,fun _ => rfl⟩
  | some a =>
    rw [d] at u
    have oa : rhs p a=true := u.1
    constructor
    · intro h;contradiction
    rintro ⟨f,s,_⟩
    have h : false=rhs p a := s a
    rw [oa] at h;contradiction

theorem decision_iff [DecidableEq V] {vs : List V} (all : ∀ i, i ∈ vs)
    (nd : vs.Nodup) (test : Detects check) (good : l.Nodup) :
    decision check p w B l=true ↔ BoundedJoin p l w B := by
  cases l with
  | nil => exact empty_decision test
  | cons i l =>
    have sep := correct_queries (w:=w) (B:=B) (p:=p) test good (List.mem_cons_self ..)
    have ⟨ok,found⟩ := weak_feasibility good (by simp)
      (radius_limits (i::l) w).1 sep (fun _ h => room_outer h)
    rw [decision,Option.isSome_iff_exists]
    exact ⟨fun ⟨x,k⟩ => room_int all nd good (ok x k),fun a => found (room_thick a)⟩

end OnlineRTSP.Join

namespace OnlineRTSP.Polytope
def halve (hit : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0,_,hi => hi
  | t+1,lo,hi =>
    if hi ≤ lo then hi else
      let mid := (lo+hi)/2
      if hit mid then halve hit t lo mid else halve hit t (mid+1) hi

def Upward (hit : Nat → Bool) := ∀ i j, i ≤ j → hit i=true → hit j=true

theorem halve_min {ok : Nat → Bool} (mono : Upward ok) {t lo hi : Nat}
    (bound : lo ≤ hi) (p : ok hi=true) (least : ∀ i, ok i=true → lo ≤ i)
    (fuel : hi-lo < 2^t) :
    ok (halve ok t lo hi)=true ∧ ∀ i, ok i=true → halve ok t lo hi ≤ i := by
  induction t generalizing lo hi with
  | zero =>
    rw [Nat.pow_zero] at fuel
    rw [halve]
    exact ⟨p,fun i h => Nat.le_trans (by omega) (least i h)⟩
  | succ n ih =>
    rw [Nat.pow_succ] at fuel
    rw [halve]
    split
    · exact ⟨p,fun i h => Nat.le_trans (by omega) (least i h)⟩
    · dsimp only
      split
      · rename_i b;exact ih (by omega) b least (by omega)
      · rename_i no
        refine ih (by omega) p ?_ (by omega)
        intro i x
        by_cases v : i ≤ (lo+hi)/2
        · exact False.elim (no (mono _ _ v x))
        · omega

def binaryMin (hit : Nat → Bool) (top : Nat) :=
  halve hit (digits top) 0 top

theorem optimize {ok : Nat → Bool} {top : Nat} (mono : Upward ok) (feasible : ok top=true) :
    ok (binaryMin ok top)=true ∧
    ∀ n, ok n=true → binaryMin ok top ≤ n :=
  halve_min mono (Nat.zero_le _) feasible (fun _ _ => Nat.zero_le _) (by
    rw [Nat.sub_zero]
    by_cases e : top=0
    · rw [e];exact Nat.pow_pos (by decide)
    · exact (Nat.log2_lt e).mp (by unfold digits;omega))

end OnlineRTSP.Polytope
