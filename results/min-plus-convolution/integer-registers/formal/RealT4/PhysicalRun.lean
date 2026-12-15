import RealT4.PhysicalFlow

noncomputable section
namespace RealT4.Machine.Phys

variable {M t p k m n : ℕ} {H : Heap} {ctx : Data} {b : ℕ → ℕ}
  {v : ℕ → Data} {f g w : Engine}

theorem passes_ok (hk : k ≤ M) (x : At H p ctx) {init : Out}
    (hs : Done M H init (v 0) t)
    (steps : ∀ i < k, On M f (.pair ctx (.pair (.nat i) (v i))) (v (i+1)) (b i)) :
    Done M H (passes f p init k) (v k) (t+∑ i ∈ Finset.range k, (b i+3)) := by
  suffices ∀ j ≤ k, Done M H (passes f p init j) (v j)
      (t+∑ i ∈ Finset.range j, (b i+3)) from this _ le_rfl
  intro j hj
  induction j with
  | zero => simpa [passes]
  | succ j ih =>
    have he : j < k := hj
    have hprev := ih he.le
    have hnum := out_nat hprev.sound (he.le.trans hk)
    have e₁ := hprev.grow.join hnum.grow le_rfl
    have harg := pack3_ok hnum.sound (x.ext e₁) hnum.resultAt
      (hprev.resultAt.ext hnum.grow)
    have hstep := steps j he _ _ harg.sound harg.resultAt
    rw [passes,Finset.sum_range_succ]
    exact hstep.prior (e₁.join harg.grow le_rfl)
      ((Nat.add_le_add_right hprev.ticks 3).trans (by omega)) (by omega)

theorem On.loop (hk : k ≤ M) (hn : On M g ctx (.nat k) n)
    (hs : On M w ctx (v 0) m)
    (steps : ∀ i < k, On M f (.pair ctx (.pair (.nat i) (v i))) (v (i+1)) (b i))
    (ht : (n+m+2+∑ i ∈ Finset.range k, (b i+3)) ≤ t) :
    On M (loop g w f) ctx (v k) t := by
  intro H p s x
  have a := hn H p s x
  have xv := x.ext a.grow
  have init := hs _ p a.sound xv
  have hb := passes_ok hk xv init steps
  change Done M H (pay ((g H p).cost+2) (passes f p (w (g H p).heap p)
    (valN (g H p).heap (g H p).ptr))) (v k) t
  rw [val_nat a.resultAt]
  exact hb.prior (a.grow.relax (show n ≤ n+2 by omega))
    (Nat.add_le_add_right a.ticks 2) (by omega)

theorem checked [Fmt A] [Fmt B] {program : Code A B} {x : A} {y : B}
    (h : Runs M program x y t) :
    On M (execute program) (pack x) (pack y) t := by
  induction h with
  | gate he hs ht =>
    rw [execute,← he]
    exact (gate_correct _ _ hs).relax ht
  | bind _ _ ht hp hq => rw [execute]; exact hp.bind hq ht
  | seq _ _ ht hp hq => rw [execute]; exact hp.seq hq ht
  | @branch X Y _ _ g a b x y m t hs _ ht ih =>
    rw [execute]
    have hb := gate_correct _ _ hs
    have sel : On M (if g.val x then execute a else execute b) (pack x) (pack y) m := by
      split <;> rename_i e <;> simpa [e] using ih
    exact On.cond hb sel (by omega)
  | scanNil ht => rw [execute]; exact On.scanNil _ ht
  | scanCons _ _ ht i j =>
    rw [execute] at j ⊢
    exact On.scanCons _ i j ht
  | @loop A B _ _ n s body x k t v b he hk hv hn hs _ ht ih =>
    have hnum := gate_correct n x hn
    have hst := gate_correct s x hs
    rw [he] at hnum
    rw [hv] at hst
    rw [execute]
    exact On.loop (v:=fun i => pack (v i)) (b:=b) hk hnum hst ih ht

/-- Deterministic encoding from the empty heap. Every leaf and every constant
arity record costs one allocation. -/
def load (H : Heap) : Data → Out
  | .nil => emit H .nil
  | .flag b => emit H (.flag b)
  | .nat n => emit H (.nat n)
  | .int i => emit H (.int i)
  | .real x => emit H (.real x)
  | .leaf a =>
    let x := load H a
    pay x.cost (tipP x.heap x.ptr)
  | .pair a b =>
    let x := load H a
    let y := load x.heap b
    pay (x.cost+y.cost) (pairP y.heap x.ptr y.ptr)

theorem load_ok {d : Data} (s : Sound M H) (hw : d.small M) :
    Done M H (load H d) d d.cells := by
  induction d generalizing H with
  | nil => exact out_nil s
  | nat n => exact out_nat s hw
  | int z => exact out_int s hw
  | real x => exact out_real s x
  | flag b => exact out_bool s b
  | leaf a ih =>
    have r := ih s hw
    exact (tip_ok r.sound r.resultAt).prior r.grow r.ticks le_rfl
  | pair a b i j =>
    have x := i s hw.1
    have y := j x.sound hw.2
    have p := pair_ok y.sound (x.resultAt.ext y.grow) y.resultAt
    exact p.prior (x.grow.join y.grow le_rfl) (Nat.add_le_add x.ticks y.ticks) le_rfl

/-- This evaluator receives only the program and the input, with no budget,
trajectory or output witness. -/
def start [Fmt X] [Fmt Y] (f : Code X Y) (x : X) : Out :=
  let z := load Heap.empty (pack x)
  pay z.cost (execute f z.heap z.ptr)

theorem from_empty [Fmt A] [Fmt B] {program : Code A B} {x : A} {y : B}
    (h : Runs M program x y t) (hsmall : (pack x).small M) :
    Done M Heap.empty (start program x) (pack y) ((pack x).cells+t) := by
  have s : Sound M Heap.empty := by intro p hp; exact (Nat.not_lt_zero p hp).elim
  have init := load_ok s hsmall
  exact (checked h _ _ init.sound init.resultAt).prior init.grow init.ticks le_rfl

end RealT4.Machine.Phys
