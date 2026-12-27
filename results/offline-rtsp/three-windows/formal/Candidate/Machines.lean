import Candidate.Serialization

/-! A fixed-control bit machine. A stack holds bits, with its head at the
    left. A transition reads empty/zero/one at one head or pushes one bit,
    or halts. The program is finite and independent of n and the calendar. -/
namespace OnlineRTSP

inductive Ins (nr nq : Nat) where
  | push (s : Fin nr) (b : Bool) (k : Fin nq)
  | pop (s : Fin nr) (empty zero one : Fin nq)
  | stop

structure Machine where
  nr : Nat
  nq : Nat
  entry : Fin nq
  input : Fin nr
  output : Fin nr
  disjoint : input ≠ output
  code : Fin nq → Ins nr nq

structure Config (m : Machine) where
  pc : Fin m.nq
  stacks : Fin m.nr → Bits

namespace Machine
def init (m : Machine) (x : Bits) : Config m :=
  ⟨m.entry, fun i => if i=m.input then x else []⟩

def step (m : Machine) (s : Config m) : Option (Config m) :=
  match m.code s.pc with
  | .stop => none
  | .push j b k => some ⟨k, fun i => if i=j then b :: s.stacks i else s.stacks i⟩
  | .pop j e z o =>
    match s.stacks j with
    | [] => some ⟨e,s.stacks⟩
    | b::bs => some ⟨if b then o else z, fun i => if i=j then bs else s.stacks i⟩

def eval (m : Machine) : Nat → Config m → Config m
  | 0,s => s
  | k+1,s =>
    match m.step s with
    | none => s
    | some u => m.eval k u

/-- The last halt test is charged. There is no padding with fictitious work. -/
inductive Runs (m : Machine) : Config m → Nat → Config m → Prop
  | done {s} (halt : m.step s = none) : Runs m s 1 s
  | next {s y z k} (go : m.step s = some y) (rest : Runs m y k z) : Runs m s (k+1) z

def Sends (m : Machine) (input : Bits) (ticks : Nat) (output : Bits) : Prop :=
  ∃ z, m.Runs (m.init input) ticks z ∧ z.stacks m.output = output

theorem Runs.functional {m : Machine} {s t t' : Config m} {p q : Nat}
    (a : m.Runs s p t) (b : m.Runs s q t') : p=q ∧ t=t' := by
  induction a generalizing t' q with
  | done h => cases b <;> grind
  | next g _ ih =>
    cases b with
    | done h => grind
    | next g' b' =>
      have e := Option.some.inj (g.symm.trans g')
      subst e
      obtain ⟨e',f'⟩ := ih b'
      exact ⟨congrArg Nat.succ e',f'⟩

theorem Sends.unique {m : Machine} {a x y : Bits} {p q : Nat}
    (hx : m.Sends a p x) (hy : m.Sends a q y) : p=q ∧ x=y := by
  obtain ⟨v,a,rfl⟩ := hx
  obtain ⟨w,b,rfl⟩ := hy
  obtain ⟨e,h⟩ := a.functional b
  exact ⟨e,by rw [h]⟩

theorem Runs.to_eval {m : Machine} {s t : Config m} {p : Nat} (r : m.Runs s p t) :
    m.eval p s = t ∧ m.step t = none := by
  induction r with
  | done h => simp [eval,h]
  | next g _ ih => rw [eval,g];exact ih

theorem step_length (m : Machine) (s t : Config m) (h : m.step s = some t) (i : Fin m.nr) :
    (t.stacks i).length ≤ (s.stacks i).length + 1 := by
  unfold step at h
  split at h
  · contradiction
  · rename_i j b k _
    have := Option.some.inj h
    subst t
    simp only;split <;> simp
  · rename_i j e z o _
    cases u : s.stacks j with
    | nil =>
      simp only [u] at h
      have := Option.some.inj h
      subst t
      simp
    | cons b bs =>
      simp only [u] at h
      have := Option.some.inj h
      subst t
      simp only
      split
      · rename_i eq; subst i;rw [u,List.length_cons];omega
      · omega

theorem Runs.space {m : Machine} {s t : Config m} {p : Nat}
    (r : m.Runs s p t) (i : Fin m.nr) :
    (t.stacks i).length ≤ (s.stacks i).length + p := by
  induction r with
  | done h => omega
  | next g _ ih => have := step_length _ _ _ g i; omega

theorem Sends.writes {m : Machine} {input out : Bits} {p : Nat}
    (r : m.Sends input p out) : out.length ≤ p := by
  obtain ⟨s,a,rfl⟩ := r
  have w := a.space m.output
  simpa [init,Ne.symm m.disjoint] using w
end Machine

/-- Explicit nonnegative integer polynomials. -/
inductive Poly where
  | const (n : Nat)
  | var
  | plus (p q : Poly)
  | times (p q : Poly)

namespace Poly
instance : Add Poly := ⟨plus⟩
instance : Mul Poly := ⟨times⟩
instance (k : Nat) : OfNat Poly k := ⟨const k⟩

def atN : Poly → Nat → Nat
  | .const n,_ => n
  | .var,n => n
  | .plus p q,n => p.atN n + q.atN n
  | .times p q,n => p.atN n * q.atN n

theorem mono (p : Poly) {m n} (h : m ≤ n) : p.atN m ≤ p.atN n := by
  induction p with
  | const => exact Nat.le_refl _
  | var => exact h
  | plus _ _ ih₁ ih₂ => exact Nat.add_le_add ih₁ ih₂
  | times _ _ ih₁ ih₂ => exact Nat.mul_le_mul ih₁ ih₂

def substP : Poly → Poly → Poly
  | .const k,_ => .const k
  | .var,p => p
  | .plus a b,p => (a.substP p) + (b.substP p)
  | .times a b,p => (a.substP p) * (b.substP p)

theorem subst_eval (p q : Poly) (n : Nat) :
    (p.substP q).atN n = p.atN (q.atN n) := by
  induction p with
  | const => rfl
  | var => rfl
  | plus a b ia ib => simp only [substP];change (_ : Poly).atN n + _ = _;rw [ia,ib];rfl
  | times a b ia ib => simp only [substP];change (_ : Poly).atN n * _ = _;rw [ia,ib];rfl
end Poly

end OnlineRTSP
