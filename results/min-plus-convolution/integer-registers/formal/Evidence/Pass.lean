import Evidence.Readout
import Evidence.Meter

namespace Evidence.Band
open RealT4 RealT4.AP MinPlus
noncomputable section

def lane (u b : ℕ) := 4096*(u+b+10)
/-- A visit pays for a constant number of address traversals of depth
10u+10, digit loops of b+1 iterations, tests, reads, writes and stack
operations. D digit shifts are charged D visits. The cubic rate allows
a quadratic bit charge at each iteration. The separate transform charge
includes circuit generation and fixed operands. -/
def visit (u b : ℕ) := (4096*(u+b+10))^3

/-- Six ordinary passes for tags, active names, routing, and input
materialization. Three sparse folds cost one visit per record each.
Dense passes include the ladder, two inputs, final accumulator,
biased comparison decoder with two cycles, fold and output tables. -/
def scans (x y q d s : ℕ) :=
  (6*(q+1)+x+y) + (s*d + s*d + s + s*d + 2*s*d + 2*s*d + 2*s*d + 3*s*d) +
    (s+d+10)


def nodes (x y q d s u : ℕ) :=
  (x+y+6*q+1+2*s+d+12*s*d)*(80*(AP.depth u+1))

variable {p : ℕ} [Fact p.Prime]

/-- Operational refinement of compute. All ladder, accumulator and
signed digit charges are counters of the corresponding runs. The
transform block has one fixed tariff per whole vector. The list ts
is still the complete tagged list. Selection is paid inside nodes. -/
def pass (f : Transform p) (u D : ℕ) (r : ℕ → ℕ)
    (X : List Left) (Y : List Right) (ts : List Query) : Run Results :=
  let s := p-1
  let b := width u f.span
  let k := b+1
  let a := Register.ladder k (s*D)
  let A := table D (fun v => table s (f.inv (fun j => atD a.val.2 (j*D+v) 0)))
  let t := three (AP.depth u) D r A X Y (qualify D ts)
  let v := table s (fun i => RealT4.Machine.Tree.fetch (AP.depth u) i t 0)
  let z := table s (f.inv (fun i => atD v i 0))
  let total := Register.chain (k*D) (fun i => atD z i 0) (List.range s)
  let d := Register.decoded b (2*s*D) total.val
  let y := recoverRows f D d.val
  let steps := nodes X.length Y.length ts.length D s u + a.cost + total.cost + d.cost
  ⟨y,(D+1+D)*f.fee + steps*(lane u b)^2⟩

theorem pass_eq (f : Transform p) (u D : ℕ) (r : ℕ → ℕ)
    (X : List Left) (Y : List Right) (ts : List Query) :
    (pass f u D r X Y ts).val = compute f u D r X Y (qualify D ts) := by
  simp only [pass,(Register.ladder_ok _ _).1,(Register.chain_range _ _ _).1,
    (Register.decoded_ok _ _ _).1]
  rfl

theorem counts (x y q d s u b : ℕ) :
    nodes x y q d s u + (2+s*d*(b+1+4)) + (1+s*((b+1)*d+4)) +
       Register.decodeSteps b (2*s*d) ≤ scans x y q d s * lane u b := by
  unfold nodes AP.depth Register.decodeSteps scans lane
  nlinarith only [Nat.zero_le u,Nat.zero_le b,Nat.zero_le x,Nat.zero_le y,Nat.zero_le q,
    Nat.zero_le s,Nat.zero_le d,Nat.zero_le (s*d),Nat.zero_le (u*x),Nat.zero_le (u*y),
    Nat.zero_le (u*q),Nat.zero_le (u*s),Nat.zero_le (u*d),Nat.zero_le (u*s*d),
    Nat.zero_le (b*x),Nat.zero_le (b*y),Nat.zero_le (b*q),Nat.zero_le (b*s),
    Nat.zero_le (b*d),Nat.zero_le (b*s*d)]

theorem pass_cost (f : Transform p) (u D : ℕ) (r : ℕ → ℕ)
    (X : List Left) (Y : List Right) (ts : List Query) :
    (pass f u D r X Y ts).cost ≤ (D+1+D)*f.fee +
      scans X.length Y.length ts.length D (p-1) * visit u (width u f.span) := by
  let b := width u f.span
  let s := p-1
  simp only [pass,(Register.ladder_ok _ _).2,(Register.chain_range _ _ _).2,
    (Register.chain_range _ _ _).1]
  refine Nat.add_le_add_left ?_ _
  change _ ≤ _ * lane u b ^ 3
  rw [show lane u b ^ 3 = lane u b * lane u b ^ 2 by ring,← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  exact (Nat.add_le_add_left (Register.decoded_ok _ _ _).2 _).trans
    (counts X.length Y.length ts.length D s u b)

end
end Evidence.Band
