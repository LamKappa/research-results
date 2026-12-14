import RealT4.Primitive

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine

variable {I J X Y : Type} [Fmt X] [Fmt Y]

/-- Uniform upper bound in the current volume. -/
structure Budget (C : Context I X) (a : I → ℕ) where
  k : ℕ
  le : ∀ i, a i ≤ bill (C.level i) (C.vol i) k

/-- Per-item cost. -/
abbrev Tiny (C : Context I X) (a : I → ℕ) := Budget C.unit a

structure Short (C : Context I X) (a : I → ℕ) where
  k : ℕ
  le : ∀ i, a i ≤ words (C.level i) k

variable {C : Context I X} {a b : I → ℕ}

def Eval.bounded (f : Eval C a) : Short C a := ⟨C.w+1+f.k,f.short⟩

def Budget.down (ha : Budget C a) (e : ∀ i, b i ≤ a i) : Budget C b :=
  ⟨ha.k,fun i => (e i).trans (ha.le i)⟩
def Budget.add (ha : Budget C a) (hb : Budget C b) : Budget C (fun i => a i+b i) :=
  ⟨ha.k+hb.k+1,fun i => b_sum (ha.le i) (hb.le i)⟩
def Budget.over (ha : Budget C a) (q : J → I) : Budget (C.over q) (fun i => a (q i)) :=
  ⟨ha.k,fun i => ha.le (q i)⟩
def Budget.const (C : Context I X) (n : ℕ) : Budget C (fun _ => n) :=
  ⟨n,fun _ => (bill_lt _ _ _).le⟩
def Budget.base (C : Context I X) : Budget C C.vol :=
  ⟨0,fun _ => (Nat.le_succ _).trans (vol_bill _ _ _)⟩

theorem Tiny.bound (ha : Tiny C a) (i : I) : a i ≤ slow (C.level i) ha.k := by
  have hb : a i ≤ bill (C.level i) 0 ha.k := ha.le i
  simpa [bill] using hb

def Tiny.level (C : Context I X) : Tiny C C.level :=
  ⟨2,fun _ => (Nat.le_succ _).trans ((h_slow _).trans (slow_bill _ _ _))⟩
def Tiny.budget (ha : Tiny C a) : Budget C a :=
  ⟨ha.k,fun i => (ha.bound i).trans (slow_bill _ _ _)⟩
def Tiny.short (ha : Tiny C a) : Short C a :=
  ⟨ha.k,fun i => (ha.bound i).trans (slow_words _ _)⟩
def Budget.times (ha : Budget C a) (hb : Tiny C b) : Budget C (fun i => a i*b i) :=
  ⟨ha.k+hb.k,fun i => b_mul (ha.le i) (hb.bound i)⟩

def Short.down (ha : Short C a) (e : ∀ i, b i ≤ a i) : Short C b :=
  ⟨ha.k,fun i => (e i).trans (ha.le i)⟩
def Short.add (ha : Short C a) (hb : Short C b) : Short C (fun i => a i+b i) :=
  ⟨ha.k+hb.k+1,fun i => w_sum (ha.le i) (hb.le i)⟩
def Short.mul (ha : Short C a) (hb : Short C b) : Short C (fun i => a i*b i) :=
  ⟨ha.k+hb.k,fun i => w_mul (ha.le i) (hb.le i)⟩
def Short.over (ha : Short C a) (q : J → I) : Short (C.over q) (fun i => a (q i)) :=
  ⟨ha.k,fun i => ha.le (q i)⟩
def Short.const (C : Context I X) (n : ℕ) : Short C (fun _ => n) :=
  ⟨n,fun _ => (words_lt _ _).le⟩

def Budget.small (ha : Budget C a) (hw : Short C C.vol) : Short C a :=
  ⟨hw.k+1+1+ha.k,fun i => (ha.le i).trans
    (w_mul (w_sum (hw.le _) (words_lt _ 1).le) (slow_words _ _))⟩

def Eval.price {t m : I → ℕ} (C : Context I X) (p : Code (ℕ × X) Y)
    (y : I → Y) (time : Budget C t) (cap : Short C m)
    (e : ∀ i, Runs (m i) p (C.entry i) (y i) (t i)) : Eval C y :=
  ⟨p,time.k+cap.k,fun i => ((e i).widen ((cap.le i).trans
    (words_mono _ (Nat.le_add_left _ _)))).relax ((time.le i).trans
      (bill_mono _ _ (Nat.le_add_right _ _)))⟩

def Eval.chip {t m : I → ℕ} {Z : Type} [Fmt Z] {x : I → Z}
    (g : Eval C x) (p : Code Z Y) (y : I → Y) (time : Budget C t) (cap : Short C m)
    (e : ∀ i, Runs (m i) p (x i) (y i) (t i)) : Eval C y :=
  g.call p (time.k+cap.k) y (fun i => ((e i).widen ((cap.le i).trans
    (words_mono _ (Nat.le_add_left _ _)))).relax ((time.le i).trans
      (bill_mono _ _ (Nat.le_add_right _ _))))

def Eval.reprice {y : I → Y} {v : I → ℕ} (f : Eval (C.rebill v) y) (h : Budget C v) :
    Eval C y := by
  let B := h.add (Budget.const C 1)
  refine ⟨f.code,B.k+f.k,fun i => ?_⟩
  exact ((f.cert i).widen (words_mono (C.level i) (Nat.le_add_left f.k B.k))).relax
    (b_mul (B.le i) (le_refl (slow (C.level i) f.k)))

end RealT4.Circuit
