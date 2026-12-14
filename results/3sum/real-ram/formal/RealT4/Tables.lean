import RealT4.FoldCompiler

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine

def addr (h k : ℕ) := (h+1)*(k+2)+1
theorem addr_spec (h k : ℕ) : Spec (words h (k+2)) (addr h k) := by
  have he : 2 ≤ words h (k+2) := by have := words_lt h (k+2);omega
  refine ⟨he,Nat.lt_two_pow_self,?_⟩
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

variable {I X Y : Type} [Fmt X] [Fmt Y] {C : Context I X}

def Context.address (C : Context I X) (k : ℕ) : Eval C (fun i => addr (C.level i) k) :=
   ((C.h.add (C.const 1)).mul (C.const (k+2))).add (C.const 1)

def addressCost (C : Context I X) (k : ℕ) : Tiny C (fun i => addr (C.level i) k) :=
  (((Tiny.level C).add (Budget.const C.unit 1)).times (Budget.const C.unit.unit (k+2))).add
    (Budget.const C.unit 1)

def Eval.emptyTree (C : Context I X) (Y : Type) [Fmt Y] :
    Eval C (fun _ => (Machine.Tree.empty : Machine.Tree Y)) :=
  .ofGate C .empty _ 0 (fun _ => rfl) (fun _ => by simp [Gate.safe])

def Eval.fetch {d j : I → ℕ} {t : I → Machine.Tree Y} {y : I → Y} (a : Eval C d)
    (ha : Tiny C d) (b : Eval C j) (f : Eval C t) (g : Eval C y) :
    Eval C (fun i => Machine.Tree.fetch (d i) (j i) (t i) (y i)) := by
  let hm := ((Short.const C 2).add ha.short).add b.bounded
  exact ((a.both (b.both f)).both g).chip Machine.Tree.fetchP _
    ((Budget.const C 40).add (ha.budget.times (Budget.const C.unit 100))) hm
    (fun i => Machine.Tree.fetchP_runs _ _ (by omega) (by omega) (by omega))

def Eval.write {d j : I → ℕ} {t : I → Machine.Tree Y} {y : I → Y} (a : Eval C d)
    (ha : Tiny C d) (b : Eval C j) (f : Eval C t) (g : Eval C y) :
    Eval C (fun i => Machine.Tree.write (d i) (j i) (y i) (t i)) := by
  let hm := ((Short.const C 2).add ha.short).add b.bounded
  exact ((a.both (b.both f)).both g).chip Machine.Tree.writeP _
    ((Budget.const C 50).add (ha.budget.times (Budget.const C.unit 160))) hm
    (fun i => Machine.Tree.writeP_runs _ _ (by omega) (by omega) (by omega))

def Eval.indexTable {xs : I → List Y} (f : Eval C xs)
    (b : Budget C (fun i => (xs i).length)) (k : ℕ)
    (h : ∀ i, (xs i).length ≤ words (C.level i) k) :
    Eval C (fun i => indexed (addr (C.level i) k) (xs i)) := by
  let row := (Budget.const C.unit 85).add
      ((addressCost C k).times (Budget.const C.unit.unit 160))
  let cost := (Budget.const C 16).add (b.times row)
  exact ((C.address k).both f).chip indexP _ cost
    (m:=fun i => words (C.level i) (k+2)) ⟨k+2,fun _ => le_rfl⟩
    (fun i => index_runs (addr_spec _ _) _ ((h i).trans (words_mono _ (by omega))))

def Eval.log {n : I → ℕ} (f : Eval C n) : Eval C (fun i => (n i).log2) := by
  let k := C.w+1+f.k
  let cost := (Budget.const C 12).add
    ((addressCost C k).budget.times (Budget.const C.unit 60))
  refine ((C.address k).both f).chip logP _ cost
    (m:=fun i => words (C.level i) (k+2)) ⟨k+2,fun _ => le_rfl⟩ ?_
  intro i
  have c := addr_spec (C.level i) k
  have h₁ : n i ≤ words (C.level i) (k+2) :=
    (f.short i).trans (words_mono _ (Nat.le_add_right k 2))
  exact logP_runs c.two c.depth h₁ (h₁.trans_lt c.full)

def Eval.pow2 {n : I → ℕ} (f : Eval C n) (t : Tiny C n)
    (w : Short C (fun i => 2^n i)) :
    Eval C (fun i => 2^n i) := by
  let cost := (Budget.const C 5).add (t.budget.times (Budget.const C.unit 10))
  exact f.chip powerP _ cost (f.bounded.add w) (fun i => powerP_runs
    (Nat.le_add_right _ _) (Nat.le_add_left _ _))

def Eval.sh {n : I → ℕ} {x : I → ℝ} (f : Eval C n) (g : Eval C x) (b : Budget C n) :
    Eval C (fun i => 2^(n i)*x i) := by
  let cost := (Budget.const C 6).add (b.times (Budget.const C.unit 10))
  exact ((f.both g).chip shift (fun i => RealT4.sh (n i) (x i)) cost f.bounded
    (fun i => shift_runs _ le_rfl)).change (fun i => sh_spec _ _)

end RealT4.Circuit
