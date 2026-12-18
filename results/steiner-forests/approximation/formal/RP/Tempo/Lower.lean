import RP.Tempo.StackBasics
namespace Tempo.Stack
open Port Bin Cell

def arm (p : Cmd) := erase ⨟ back ⨟ p
def check (u p q : Cmd) := duplicate ⨟ u ⨟ .branch data .one (arm p) (arm q)

theorem arm_ready {c x y n} (h : Processor c x y n) (z : Cell) (A B P : Tape) :
    Does (arm c) (state (z.wire++A) (x.wire++B) P) (state (y.wire++A) B P)
      (2+price z+price x+n) :=
  ((erase_ok z _ _ _).next ((back_ok x _ _ _).next (h A B P))).enlarge (by omega)

theorem shape (y : Cell) (A B P : Tape) :
    sees .one ((state (y.wire++A) B P).read data) = y.yes := by cases y <;> rfl

theorem check_ok {t a b : Code} {u p q : Cmd} {F K L : ℕ}
    (he : Models t u F) (h : Models a p K) (g : Models b q L) :
    Models (.branch t a b) (check u p q) (F+K+L+100) := by
  intro x A B P
  let y := (t.run x).1
  let z := if y.yes then a.run x else b.run x
  have hc : Does (.branch data .one (arm p) (arm q))
      (state (y.wire++A) (x.wire++B) P) (state (z.1.wire++A) B P)
      (1+(2+price y+price x+(K+L)*z.2)) := by
    by_cases hl : y.yes=true
    · rw [show z=a.run x from ite_eq_left hl]
      apply Does.yes
      · exact (arm_ready (h x) _ _ _ _).enlarge (by rw [Nat.add_mul];omega)
      exact (shape ..).trans hl
    rw [show z=b.run x from ite_eq_right hl]
    apply Does.no
    · exact (arm_ready (g x) _ _ _ _).enlarge (by rw [Nat.add_mul];omega)
    exact (shape ..).trans (Bool.eq_false_iff.mpr hl)
  have r := (dup_ok x A B P).next ((he x _ _ _).next hc)
  refine r.enlarge ?_
  change _ ≤ (F+K+L+100)*((t.run x).2+z.2+fee x z.1)
  have hv : y.wire.length ≤ (t.run x).2 := charge_out t x
  simp only [price,fee,Nat.add_mul,Nat.mul_add]
  omega

def lower : Code → Cmd
  | .arg => .skip
  | .const v => putCell v
  | .left => getLeft
  | .right => getRight
  | .seq a b => lower a ⨟ lower b
  | .both a b => Combining (lower a) (lower b)
  | .branch t a b => check (lower t) (lower a) (lower b)
  | .scan a => sweep (lower a)

def factor : Code → ℕ
  | .seq a b | .both a b => factor a + factor b + 100
  | .branch t a b => factor t + factor a + factor b + 100
  | .scan a => factor a + 100
  | _ => 100

/-- The elapsed time of each finite bit-stack program has an explicit
bound. A single program handles every input tree and every suffix. -/
theorem implements (f : Code) : Models f (lower f) (factor f) := by
  induction f with
  | arg => exact ident
  | const a => exact constant a
  | left => exact left
  | right => exact right
  | seq _ _ h g => exact seq_ok h g
  | both _ _ h g => exact both_ok h g
  | branch _ _ _ h g j => exact check_ok h g j
  | scan _ h => exact sweep_ok h

def bare (x : Tape) := state x [] []
def Computes (p : Cmd) (x y : Tape) (t : ℕ) :=
  Does p (bare x) (bare y) t

theorem on_bits (f : Code) (x : Cell) :
    Computes (lower f) x.wire (f.run x).1.wire (factor f*(f.run x).2) := by
  have h := implements f x [] [] []
  rw [List.append_nil,List.append_nil] at h
  exact h

theorem unique {p x y z m n} (h : Computes p x y m) (g : Computes p x z n) : y=z := by
  obtain ⟨_,h,_⟩ := h
  obtain ⟨_,g,_⟩ := g
  exact congrArg Store.a (h.unique g).1

end Tempo.Stack
