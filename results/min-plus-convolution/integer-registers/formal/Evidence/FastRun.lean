import Evidence.FastCost

/-! Evaluation on ordinary residues and on auxiliary integer registers.
The intermediate tables are finite indexed arrays, with one write to
each output coordinate. Their dependent types fix all allocated bounds.
The clock is ghost data, separate from the wire values. -/
namespace Evidence.Fast

def scale : ℕ → ℕ → ℤ → ℤ
  | 0, _, _ => 0
  | k+1, c, v =>
    let w := scale k (c/2) v
    let z := w+w
    if c%2=0 then z else z+v

theorem scale_eq (k c : ℕ) (v : ℤ) (hc : c < 2^k) : scale k c v = (c:ℤ)*v := by
  induction k generalizing c with
  | zero =>
    rw [pow_zero] at hc
    simp [show c=0 by omega,scale]
  | succ k ih =>
    rw [pow_succ] at hc
    rw [scale,ih _ (by omega)]
    split
    · have e : (c:ℤ) = 2*↑(c/2:ℕ) := by omega
      rw [e]; ring
    · have e : (c:ℤ) = 2*↑(c/2:ℕ)+1 := by omega
      rw [e]; ring

/-- Binary powering for the short constants. -/
def power {p : ℕ} (x : ZMod p) : ℕ → ℕ → ZMod p
  | 0, _ => 1
  | k+1,e =>
    let a := power x k (e/2)
    let b := a*a
    if e%2=0 then b else b*x

theorem power_eq {p : ℕ} (x : ZMod p) (k e : ℕ) (he : e < 2^k) :
    power x k e = x^e := by
  induction k generalizing e with
  | zero =>
    rw [pow_zero] at he
    simp [show e=0 by omega,power]
  | succ k ih =>
    rw [pow_succ] at he
    rw [power,ih _ (by omega),← pow_add]
    split
    · exact congrArg (fun t => x^t) (by omega : e/2+e/2=e)
    · rw [← pow_succ]
      exact congrArg (fun t => x^t) (by omega : e/2+e/2+1=e)

structure Trace (T : Type) where
  val : T
  ticks : ℕ

namespace Net
variable {p : ℕ} {R A B : Type}

/-- The scalar width gives a uniform iteration budget for each constant.
The same allowance pays for field and integer execution. A row reads k
wire indices and k short coefficients, computes each scaled term, adds
it to the running sum, and writes its result. The last two branches
materialize subarrays and the fixed side before their consumers. -/
def units (p : ℕ) := 16*(p.log2+2)

def execute : {R : Type} → [CommRing R] → (ZMod p → R → R) →
    {A B : Type} → Net p A B → (A → R) → Trace (B → R)
  | _, _, c, _, _, @Net.row _ _ B _ _ k f, x =>
    ⟨bank (fun b => ∑ j : Fin k, c (f b j).2 (x (f b j).1)),
      (3*k+1)*Fintype.card B * units p⟩
  | _, _, c, _, _, .seq f g, x =>
    let a := execute c f x
    let b := execute c g a.val
    ⟨b.val,a.ticks+b.ticks⟩
  | _, _, c, _, _, @Net.copies _ _ _ _ _ _ f, x =>
    let t := bank (fun i => execute c (f i) (fun j => x (i,j)))
    ⟨fun j => (t j.1).val j.2, ∑ i, (t i).ticks⟩
  | _, _, c, _, _, .prep f z g, x =>
    let a := execute (fun i v => i*v) f z
    let b := execute c (g a.val) x
    ⟨b.val,a.ticks+b.ticks⟩

theorem execute_ok (f : Net p A B) {R : Type} [CommRing R]
    (c : ZMod p → R → R) (r : ZMod p → R)
    (e : ∀ i x, c i x = r i * x) (x : A → R) :
    (execute c f x).val = eval r f x ∧ (execute c f x).ticks = f.count * units p := by
  induction f generalizing R with
  | row k g => simp only [execute,bank_eq,eval,e,count,and_self]
  | seq f g i j =>
    obtain ⟨a,b⟩ := i c r e x
    obtain ⟨u,v⟩ := j c r e (eval r f x)
    simp only [execute,count,a,b,u,v,add_mul]
    constructor <;> trivial
  | copies f i =>
    rw [execute]
    simp only [bank_eq]
    constructor
    · funext j
      exact congrFun (i j.1 c r e (fun a => x (j.1,a))).1 j.2
    · rw [count,Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => (i j c r e _).2
  | prep f z g i j =>
    have a := i (R:=ZMod p) (fun a b => a*b) id (by intros; rfl) z
    have b := j (f.short z) c r e x
    simp only [execute,count,a.1,a.2,add_mul]
    exact ⟨b.1,congrArg (fun k => f.count*units p+k) b.2⟩

def evalZ (f : Net p A B) (x : A → ℤ) :=
  execute (fun i v => scale (p.log2+1) i.val v) f x

def evalP (f : Net p A B) (x : A → ZMod p) :=
  execute (fun i v => i*v) f x

theorem evalZ_ok [NeZero p] (f : Net p A B) (x : A → ℤ) :
    (evalZ f x).val = f.wide x ∧ (evalZ f x).ticks = f.count * units p :=
  execute_ok f (fun i v => scale (p.log2+1) i.val v) (fun i => (i.val:ℤ))
    (fun i v => scale_eq (p.log2+1) i.val v ((ZMod.val_lt i).trans Nat.lt_log2_self)) x
theorem evalP_ok (f : Net p A B) (x : A → ZMod p) :
    (evalP f x).val = f.short x ∧ (evalP f x).ticks = f.count * units p :=
  execute_ok f _ _ (fun _ _ => rfl) x

end Net
end Evidence.Fast
