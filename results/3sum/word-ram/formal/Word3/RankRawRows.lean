import Word3.RankRawDigit

namespace Word3.Rank.Raw
open Word3.Ram Word3.Carry DotRam BatchRam
variable {p b x c i z a s w j r d M n : ℕ} [hp : Fact p.Prime] {m : Store}

def one (p : ℕ) : Code :=
  next (.input 10 6) <|
  next (.bin 10 .add 10 2) <|
  next (.copy 11 3) <|
  next (.const 12 0) <|
  next (.copy 9 0) <|
  .seq (.loop 9 (digitCode p)) <|
  next (.bin 6 .add 6 5) <|
  .atom (.bin 7 .sub 7 5)

structure State (m : Store) (d M c b j n a : ℕ) : Prop where
  width : m 0 = d
  shift : m 2 = M
  bits : m 3 = c
  base : m 4 = b
  one : m 5 = 1
  input : m 6 = j
  left : m 7 = n
  ptr : m 8 = a
  two : m 16 = 2

def Frame (m u : Store) (a n : ℕ) : Prop :=
  ∀ j, (j < 6 ∨ 16 ≤ j) → (j < a ∨ a+n ≤ j) → u j = m j

theorem digits_run (I : Store) (r : ℕ) (hs : s ≤ w) (hw : p ≤ w)
    (hb : 2 ≤ b) (hp' : 4*b < p) (hx : x ≤ w) (hc : c ≤ w)
    (ha : 17 ≤ a) (hlen : a+i+z ≤ s) (state : DigState m a b x c i z) :
    ∃ out, Run I r s w (.loop 9 (digitCode p)) m out (z*224+3) ∧
      out 8 = ↑(a+i+z) ∧ Outside m out (a+i) z ∧
      ∀ j, i ≤ j → j < i+z → out (a+j) = ↑(stepInt b x c j : ZMod p).val := by
  induction z generalizing m i with
  | zero =>
    exact ⟨m,.stop (by omega) (by simpa using state.left),state.ptr,
      fun _ _ _ => rfl,fun j hj hj' => by omega⟩
  | succ z ih =>
    obtain ⟨u,r₁,s₁,h₁,hout⟩ := step_run I r hs hw hb hp' hx hc ha hlen state
    obtain ⟨v,r₂,hend,h₂,hres⟩ := ih (by omega) s₁
    refine ⟨v,?_,?_,?_,?_⟩
    · rw [show z.succ*224+3 = 220+(z*224+3)+4 by omega]
      exact .next (by omega) (by rw [state.left];omega) r₁ r₂
    · rw [show a+i+z.succ = a+(i+1)+z by omega]
      exact hend
    · intro j hj h
      exact (h₂ j hj (by omega)).trans (h₁ j hj (by omega))
    intro j hj hj'
    rcases eq_or_lt_of_le hj with rfl|he
    · exact (h₂ _ (by omega) (Or.inl (by omega))).trans hout
    · exact hres j he (by omega)

theorem one_run (I : Store) (hs : s ≤ w) (hr : r ≤ w) (hw : p ≤ w)
    (hb : 2 ≤ b) (hp' : 4*b < p) (hM : 2*M ≤ w) (hc : c ≤ w)
    (ha : 17 ≤ a) (hlen : a+d ≤ s) (hj : j < r) (hn : n+1 ≤ w)
    (st : State m d M c b j (n+1) a) (hval : (I j).natAbs ≤ M) :
    ∃ out, Run I r s w (one p) m out (d*224+122) ∧
      State out d M c b (j+1) n (a+d) ∧ Frame m out a d ∧
      Block out a (rawVector p d b (shifted M (I j)) c) := by
  let x := shifted M (I j)
  have hx : x ≤ w := (shifted_bound hval).trans hM
  let u₁ := set m 10 (I j)
  let u₂ := set u₁ 10 x
  let u₃ := set u₂ 11 c
  let u₄ := set u₃ 12 0
  let u₅ := set u₄ 9 d
  have r₁ : Run I r s w (.atom (.input 10 6)) m u₁ 16 :=
    atom_value (i := .input 10 6) (z := I j)
      (by simp [Instr.access,st.input];omega)
      (by rw [Instr.value,st.input,Int.toNat_natCast]) (by omega)
  have r₂ : Run I r s w (.atom (.bin 10 .add 10 2)) u₁ u₂ 16 :=
    atom_value (i := .bin 10 .add 10 2) (z := ↑x)
      (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u₁,Ram.set,st.shift,x,shifted_eq hval])
      (by rw [Int.natAbs_natCast];exact hx)
  have r₃ : Run I r s w (.atom (.copy 11 3)) u₂ u₃ 16 :=
    atom_value (i := .copy 11 3) (z := ↑c) (by simp [Instr.access];omega)
      (by simp [Instr.value,u₂,u₁,Ram.set,st.bits])
      (by rw [Int.natAbs_natCast];exact hc)
  have r₄ : Run I r s w (.atom (.const 12 0)) u₃ u₄ 16 :=
    atom_value (i := .const 12 0) (z := 0) (by simp [Instr.access];omega) rfl (by simp)
  have r₅ : Run I r s w (.atom (.copy 9 0)) u₄ u₅ 16 :=
    atom_value (i := .copy 9 0) (z := ↑d) (by simp [Instr.access];omega)
      (by simp [Instr.value,u₄,u₃,u₂,u₁,Ram.set,st.width])
      (by rw [Int.natAbs_natCast];omega)
  have pres (t) (ht : t < 8 ∨ 16 ≤ t) : u₅ t = m t :=
    (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans
    ((set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)))))
  have start : DigState u₅ a b x c 0 d := by
    constructor <;> simp [u₅,u₄,u₃,u₂,u₁,Ram.set,st.base,st.one,st.ptr,st.two,previous]
  obtain ⟨v,run,endptr,hf,hout⟩ := digits_run I r hs hw hb hp' hx hc ha hlen start
  have hold (t) (ht : t < 8 ∨ t = 16) : v t = m t :=
    (hf _ (by omega) (by omega)).trans (pres _ (by omega))
  let v₁ := set v 6 (↑(j+1) : ℤ)
  let v₂ := set v₁ 7 n
  have r₆ : Run I r s w (.atom (.bin 6 .add 6 5)) v v₁ 16 :=
    atom_value (i := .bin 6 .add 6 5) (z := ↑(j+1))
      (by simp [Instr.access];omega)
      (by rw [Instr.value,hold 6 (by decide),hold 5 (by decide),st.input,st.one,Op.eval];omega)
      (by rw [Int.natAbs_natCast];omega)
  have r₇ : Run I r s w (.atom (.bin 7 .sub 7 5)) v₁ v₂ 16 :=
    atom_value (i := .bin 7 .sub 7 5) (z := ↑n)
      (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,v₁,Ram.set,hold 7 (by decide),hold 5 (by decide),st.left,st.one])
      (by rw [Int.natAbs_natCast];omega)
  have runAll := Run.seq r₁ <| Run.seq r₂ <| Run.seq r₃ <| Run.seq r₄ <| Run.seq r₅ <|
    Run.seq run (Run.seq r₆ r₇)
  have frame (t) (ht : t<6 ∨ 8≤t) : v₂ t = v t :=
    (set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))
  have fixed (t) (ht : t<6 ∨ t=16) : v₂ t = m t :=
    (frame _ (by omega)).trans (hold _ (by omega))
  refine ⟨v₂,?_,?_,?_,?_⟩
  · rw [show d*224+122 = 16+(16+(16+(16+(16+(d*224+3+(16+16+1)+1)+1)+1)+1)+1)+1 by omega]
    exact runAll
  · exact ⟨(fixed _ (by decide)).trans st.width,(fixed _ (by decide)).trans st.shift,
      (fixed _ (by decide)).trans st.bits,(fixed _ (by decide)).trans st.base,
      (fixed _ (by decide)).trans st.one,(set_ne _ _ (by decide)).trans (set_same _ _ _),
      set_same _ _ _, (frame _ (by decide)).trans endptr, (fixed _ (by decide)).trans st.two⟩
  · intro t ht h
    exact (frame _ (by omega)).trans ((hf _ (by omega) (by omega)).trans (pres _ (by omega)))
  intro t
  exact (frame _ (by omega)).trans (hout _ (by omega) (by omega))


def segment (p : ℕ) : Code := .loop 7 (one p)

theorem segment_run (I : Store) (hs : s ≤ w) (hr : r ≤ w) (hw : p ≤ w)
    (hb : 2 ≤ b) (hp' : 4*b < p) (hM : 2*M ≤ w) (hc : c ≤ w)
    (ha : 17 ≤ a) (hlen : a+n*d ≤ s) (hj : j+n ≤ r)
    (st : State m d M c b j n a) (hval : ∀ i : Fin n, (I (j+i.val)).natAbs ≤ M) :
    ∃ out, Run I r s w (segment p) m out (n*(d*224+126)+3) ∧
      State out d M c b (j+n) 0 (a+n*d) ∧ Frame m out a (n*d) ∧
      MatrixData out a (fun i : Fin n => rawVector p d b (shifted M (I (j+i.val))) c) := by
  induction n generalizing m j a with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero]
    exact ⟨m,.stop (by omega) (by simpa using st.left),st,fun _ _ _ => rfl,fun i => i.elim0⟩
  | succ n ih =>
    rw [Nat.succ_mul] at hlen
    have hfirst : (I j).natAbs ≤ M := by simpa using hval 0
    obtain ⟨u,r₁,h₁,hf,hout⟩ := one_run I hs hr hw hb hp' hM hc ha (by omega) (by omega)
      (by omega) st hfirst
    have htail (i : Fin n) : (I (j+1+i.val)).natAbs ≤ M := by
      rw [show j+1+i.val = j+i.succ.val by simp;omega]
      exact hval i.succ
    obtain ⟨v,r₂,h₂,hf',hres⟩ := ih (by omega) (by omega) (by omega) h₁ htail
    refine ⟨v,?_,?_,?_,?_⟩
    · rw [show n.succ*(d*224+126)+3 = d*224+122+(n*(d*224+126)+3)+4 by
        rw [Nat.succ_mul];omega]
      exact .next (by omega) (by rw [st.left];omega) r₁ r₂
    · rw [show j+n.succ = j+1+n by omega, Nat.succ_mul,show a+(n*d+d) = a+d+n*d by omega]
      exact h₂
    · rw [Nat.succ_mul]
      intro l hi he
      exact (hf' _ hi (by omega)).trans (hf _ hi (by omega))
    intro i k
    dsimp only
    cases i using Fin.cases with
    | zero =>
      rw [Fin.val_zero,Nat.zero_mul,Nat.add_zero,Nat.add_zero]
      exact (hf' _ (by omega) (Or.inl (by omega))).trans (hout k)
    | succ i =>
      rw [show a+i.succ.val*d = a+d+i.val*d by rw [Fin.val_succ,Nat.succ_mul];omega,
        show j+i.succ.val = j+1+i.val by simp;omega]
      exact hres i k

end Word3.Rank.Raw
