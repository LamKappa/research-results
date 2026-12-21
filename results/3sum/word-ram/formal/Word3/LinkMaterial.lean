import Word3.LinkFrame

/-! Key generation emits the actual interleaved record at the current
zero-based row. The second field is always the one-based cursor. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

variable {A : Type} {S : Array A} {R T : Spec} {P : Store → Prop} {f : ℕ}

def recordSlot (a : ℕ) := Term.op .add (.reg a) (.op .mul (num 2) (.reg 18))
def labelSlot (a : ℕ) := Term.op .add (recordSlot a) (num 1)
def labelValue := Term.op .add (.reg 18) (num 1)

def record (a : ℕ) :=
  Code.seq (tmp.store (recordSlot a) (.reg 40)) (tmp.store (labelSlot a) labelValue)

variable {q : Spec}

theorem record_run (v : Valid q D)
    (lo : 44 ≤ q.s) (hi : i < q.N) (ha : m q.a = q.s) (hx : m 18 = i)
    (hy : m 40 = q.code i) :
    Achieves D (record q.a) m 400 fun n =>
      n (q.s+2*i) = q.code i ∧ n (q.s+2*i+1)=label i ∧
      ∀ j ≥ 16, (j < q.s+2*i ∨ q.s+2*i+1 < j) → n j=m j := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := v.bounds
  have h7 := v.codes.codes i hi
  have hp : Good D m (recordSlot q.a) (q.s+2*i) := by
    simp [Good,recordSlot,Term.Ready,Term.val,Term.External,Op.eval,num,ha,hx]
    omega
  have hk : Good D m (.reg 40) (q.code i) := by
    simp [Good,Term.Ready,Term.val,Term.External,hy]
    omega
  have h0 := hp.put hk (by omega) (by simp [Term.height,tmp,Temp.span,recordSlot,num];omega)
  let x := Ram.set m (q.s+2*i) (q.code i)
  have h18 : x 18 = i := (set_ne _ _ (by omega : 18 ≠ q.s+2*i)).trans hx
  have hc : x q.a = q.s := (set_ne _ _ (by omega : q.a ≠ q.s+2*i)).trans ha
  have hval : Good D x labelValue (i+1) := by
    simp [Good,labelValue,Term.Ready,Term.val,Term.External,Op.eval,num,h18]
    omega
  have hptr : Good D x (labelSlot q.a) (q.s+2*i+1) := by
    simp [Good,labelSlot,recordSlot,Term.Ready,Term.val,Term.External,Op.eval,num,hc,h18]
    omega
  have h8 := hptr.put hval (by omega)
    (by simp [Term.height,tmp,Temp.span,labelSlot,labelValue,recordSlot,num];omega)
  obtain ⟨n,t,r,tb,hf⟩ := (h0.seq h8).exec
  refine ⟨n,t,r,?_,?_,?_,?_⟩
  · simp only [Term.charge,labelSlot,labelValue,recordSlot,num] at tb
    omega
  · rw [hf _ (.inr (by change 16 ≤ _;omega)),set_ne _ _ (by omega)]
    exact set_same ..
  · rw [hf _ (.inr (by change 16 ≤ _;omega)),set_same]
    rfl
  · intro j hj hu
    rw [hf _ (.inr hj),set_ne _ _ (by omega),show x j = m j from set_ne _ _ (by omega)]

def Produce (P : Store → Prop) (D : Device) (f : ℕ) (body : Code) (fee i z : ℕ) :=
  ∀ m, P m → Fits D.limit m → m 18 = (i:ℤ) →
    Achieves D body m fee fun n => n 40 = z ∧ Saves f 40 m n

def PreserveRange (f a b : ℕ) (m n : Store) :=
  (∀ j, 19 ≤ j → j < 40 → n j=m j) ∧ (∀ j ≥ f, j < a ∨ b ≤ j → n j=m j)

def Local (f a b : ℕ) (P : Store → Prop) :=
  ∀ m n, P m → (∀ j ≥ f, j < a ∨ b ≤ j → n j=m j) → P n

def fillBody (a : ℕ) (body : Code) := Code.seq body (record a)
def fill (a : ℕ) (body : Code) := Code.seq (.atom (.copy 18 (a+1))) (sweep (fillBody a body))
def fillTime (N fee : ℕ) := 20+N*(fee+473)

end Word3.Probe.Link
