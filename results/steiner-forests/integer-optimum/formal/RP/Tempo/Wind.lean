import RP.Tempo.Macros

namespace Tempo.Stack
open Port Bin Cell

def pushHead := .pop data ⨟ store ⨟ .push todo true

def reverseFrames : Cell → Tape → Tape
  | tip,P => P
  | node a t,P => reverseFrames t (true::(a.wire++P))

theorem forward (l : Cell) (A B P : Tape) :
    Prefix data .one pushHead (state (l.wire++A) B P)
      (state (false::A) B (reverseFrames l P)) (20*l.wire.length) := by
  induction l generalizing P with
  | tip =>
    intro u m h
    exact h.enlarge (Nat.le_add_left ..)
  | node a t _ ih =>
    have h := (unmark (a.wire++(t.wire++A)) B P true).next
      ((store_ok a _ _ _).next (remember _ _ _ true))
    have b : Prefix data .one pushHead _ _ _ := Prefix.one rfl h
    have v := b.next (ih _)
    simp only [wire,List.cons_append,List.append_assoc,List.length_cons,List.length_append,
      reverseFrames]
    exact v.more (by unfold price;omega)

def prepare := .pop todo ⨟ fetch ⨟ .push data true ⨟ clone ⨟ .push data true
def popHead (p : Cmd) := prepare ⨟ p

theorem filled (x a b : Cell) (A B P : Tape) :
    Does prepare (state (b.wire++A) (x.wire++B) (true::(a.wire++P)))
        (state ((frame x a b).wire++A) (x.wire++B) P)
        (20*(frame x a b).wire.length) := by
  have h := (forget (b.wire++A) (x.wire++B) (a.wire++P) true).next
    ((fetch_ok a _ _ _).next ((mark _ _ _ true).next
      ((clone_ok x _ _ _).next (mark _ _ _ true))))
  simp only [frame,wire,List.cons_append,List.append_assoc,List.length_cons,List.length_append]
  exact h.enlarge (by unfold price;omega)

theorem delivered {p : Cmd} {f : Cell → Outcome} {K : ℕ}
    (h : ∀ u,Processor p u (f u).1 (K*(f u).2))
    (ht : ∀ u, u.wire.length ≤ (f u).2)
    (x a b : Cell) (A B P : Tape) :
    let u := frame x a b
    Prefix todo .one (popHead p)
       (state (b.wire++A) (x.wire++B) (true::(a.wire++P)))
       (state ((f u).1.wire++A) (x.wire++B) P)
       ((K+22)*(f u).2) := by
  intro u
  have hs : Prefix todo .one (popHead p) _ _ _ :=
    Prefix.one rfl ((filled x a b A B P).next (h u A _ _))
  refine hs.more ?_
  rw [Nat.add_mul]
  change 1+(1+20*u.wire.length+K*(f u).2) ≤ _
  have hx := ht u
  have he : 1 ≤ u.wire.length := by rw [Cell.length];omega
  omega

theorem backward {p : Cmd} {f : Cell → Outcome} {K : ℕ}
    (h : ∀ u,Processor p u (f u).1 (K*(f u).2))
    (ht : ∀ u, u.wire.length ≤ (f u).2)
    (x b l : Cell) (A B P : Tape) :
    let z := walk f x b l
    Prefix todo .one (popHead p)
      (state (b.wire++A) (x.wire++B) (reverseFrames l P))
      (state (z.1.wire++A) (x.wire++B) P) ((K+22)*z.2) := by
  induction l generalizing P with
  | tip =>
    intro z u m h0
    exact h0.enlarge (Nat.le_add_left ..)
  | node a t _ ih =>
    have b₀ := ih (true::(a.wire++P))
    have hh := delivered h ht x a (walk f x b t).1 A B P
    exact (Prefix.next b₀ hh).more (by
      simp only [walk,tick]
      rw [Nat.mul_add, Nat.mul_add]
      omega)
end Tempo.Stack
