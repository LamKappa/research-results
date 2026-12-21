import Word3.LinkFull

/-! Signed one-cell update. The rejection branch accesses no result
address or factor. The accepting branch loads the current value and
charges the signed product, subtraction and store separately. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

open scoped Classical

def patch :=
  Code.seq (.atom (.load 0 41))
    (.seq (.atom (.bin 1 .mul 42 43))
      (.seq (.atom (.bin 0 .sub 0 1)) (.atom (.store 41 0))))

def submit := Code.test 40 .skip patch

theorem raw_debit (hs : 43 < D.words) (hj : 44 ≤ j) (ha : j < D.words)
    (fit : Fits D.limit m) (ptr : m 41 = j)
    (prod : (m 42 * m 43).natAbs ≤ D.limit)
    (sub : (m j - m 42 * m 43).natAbs ≤ D.limit) :
    Achieves D patch m 67 fun n =>
      n j = m j - m 42 * m 43 ∧ ∀ i ≥ 2, i ≠ j → n i = m i := by
  let u := Ram.set m 0 (m j)
  let v := Ram.set u 1 (m 42 * m 43)
  let w := Ram.set v 0 (m j - m 42 * m 43)
  let y := Ram.set w j (m j - m 42 * m 43)
  have ht : (m 41).toNat = j := by rw [ptr,Int.toNat_natCast]
  have r0 : Run D.input D.length D.words D.limit (.atom (.load 0 41)) m u 16 := by
    have he := Run.atom (input:=D.input) (r:=D.length) (s:=D.words) (w:=D.limit) (m:=m)
      (a:=.load 0 41) (by simp only [Instr.access];omega)
      (by simp only [Instr.value,ht];exact fit j)
    simpa only [Instr.step,Instr.dest,Instr.value,ht] using he
  have r1 : Run D.input D.length D.words D.limit (.atom (.bin 1 .mul 42 43)) u v 16 := by
    have he := Run.atom (input:=D.input) (r:=D.length) (s:=D.words) (w:=D.limit) (m:=u)
      (a:=.bin 1 .mul 42 43) (by simp only [Instr.access];omega)
      (by simpa [Instr.value,u,Ram.set,Op.eval] using prod)
    simpa [Instr.step,Instr.dest,Instr.value,u,v,Ram.set,Op.eval] using he
  have r2 : Run D.input D.length D.words D.limit (.atom (.bin 0 .sub 0 1)) v w 16 := by
    have he := Run.atom (input:=D.input) (r:=D.length) (s:=D.words) (w:=D.limit) (m:=v)
      (a:=.bin 0 .sub 0 1) (by simp only [Instr.access];omega)
      (by simpa [Instr.value,v,u,Ram.set,Op.eval] using sub)
    simpa [Instr.step,Instr.dest,Instr.value,w,v,u,Ram.set,Op.eval] using he
  have r3 : Run D.input D.length D.words D.limit (.atom (.store 41 0)) w y 16 := by
    have h41 : w 41 = j := by simp [w,v,u,Ram.set,ptr]
    have he := Run.atom (input:=D.input) (r:=D.length) (s:=D.words) (w:=D.limit) (m:=w)
      (a:=.store 41 0) (by simp only [Instr.access];omega)
      (by rw [Instr.value,show w 0 = _ from set_same ..];exact sub)
    simpa only [Instr.step,Instr.dest,Instr.value,h41,Int.toNat_natCast,
      show w 0 = m j - m 42*m 43 from set_same ..] using he
  refine ⟨y,_,r0.seq (r1.seq (r2.seq r3)),le_rfl,set_same ..,?_⟩
  intro i hi h
  simp [y,w,v,u,Ram.set,h,show i ≠ 0 by omega,show i ≠ 1 by omega]

structure Array (A : Type) where
  valid : A → Prop
  atWord : A → ℕ
  inj : Set.InjOn atWord {i | valid i}

variable {A : Type}

abbrev State (A : Type) := ℕ × (A → ℤ)

noncomputable def effect (δ : ℕ) (accept : Prop) (k : A) (x y : ℤ) : State A :=
  (δ,fun a => if accept ∧ k = a then -(x*y) else 0)

structure Held (S : Array A) (v : State A) (m : Store) : Prop where
  val : ∀ a, S.valid a → m (S.atWord a) = v.2 a
  mag : ∀ a, S.valid a → (v.2 a).natAbs ≤ v.1

def OutsideArray (S : Array A) (m n : Store) : Prop :=
  ∀ j ≥ 18, (∀ a, S.valid a → j ≠ S.atWord a) → n j = m j

structure Decoded (S : Array A) (δ : ℕ) (accept : Prop) (k : A) (x y : ℤ) (m : Store) : Prop where
  flag : m 40 ≠ 0 ↔ accept
  valid : accept → S.valid k
  ptr : accept → m 41 = S.atWord k
  first : accept → m 42 = x
  second : accept → m 43 = y
  bound : accept → (x*y).natAbs ≤ δ

def FitsArray (D : Device) (S : Array A) :=
  43 < D.words ∧ ∀ i, S.valid i → 44 ≤ S.atWord i ∧ S.atWord i < D.words

variable {S : Array A} {v : State A} {δ : ℕ} {accept : Prop} {k : A} {x y : ℤ}

theorem submit_run (hs : FitsArray D S) (fit : Fits D.limit m) (hv : Held S v m)
    (dec : Decoded S δ accept k x y m) (cap : v.1+δ ≤ D.limit) :
    Achieves D submit m 70 fun n =>
      Held S (v+effect δ accept k x y) n ∧ OutsideArray S m n ∧ Fits D.limit n := by
  have hm := hs.1
  apply Achieves.branch (by omega : 40 < D.words)
  · intro h0
    have ha : ¬accept := fun h => dec.flag.mpr h h0
    refine (Achieves.skip ?_).le (by decide)
    refine ⟨⟨?_,?_⟩,fun _ _ _ => rfl,fit⟩
    · intro a h
      simpa [effect,ha] using hv.val a h
    · intro a h
      simpa [effect,ha] using (hv.mag a h).trans (Nat.le_add_right _ δ)
  · intro h0
    have ha := dec.flag.mp h0
    have hk := dec.valid ha
    have hx := dec.first ha
    have hy := dec.second ha
    have hd := dec.bound ha
    have ht : ∀ a, S.valid a → (v.2 a - x*y).natAbs ≤ v.1+δ := fun a h =>
      (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hv.mag a h) hd)
    obtain ⟨h1,h2⟩ := hs.2 k hk
    obtain ⟨n,t,r,hcost,hk',hf⟩ := raw_debit hm h1 h2 fit (dec.ptr ha)
      (by rw [hx,hy];omega) (by rw [hx,hy,hv.val k hk];exact (ht k hk).trans cap)
    refine ⟨_,_,r,hcost,⟨?_,?_⟩,fun j hj h => hf j (by omega) (h k hk),r.safe fit⟩
    · intro a h
      by_cases he : k=a
      · subst a
        simpa [effect,ha,hx,hy,hv.val k hk,sub_eq_add_neg] using hk'
      · have ne : S.atWord a ≠ S.atWord k := fun e => he (S.inj hk h e.symm)
        simpa [effect,ha,he] using (hf _ (by have := hs.2 a h;omega) ne).trans (hv.val a h)
    · intro a h
      by_cases he : k=a
      · subst a
        simpa [effect,ha,sub_eq_add_neg] using ht k hk
      · simpa [effect,ha,he] using (hv.mag a h).trans (Nat.le_add_right _ δ)

end Word3.Probe.Link
