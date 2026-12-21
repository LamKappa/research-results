import Word3.CopyTail

/-! Reclaim the low scratch words by putting the source pointer of each
missing answer word into its own slot before the final indirect loads. -/
namespace Word3.Copy
open Ram

def seed := Code.seq (.atom (.copy 0 1)) (.atom (.const 5 1))

def prepare : Nat → Code
  | 0 => seed
  | j+1 => .seq (prepare j) (.atom (.bin (j+1) .add j 5))

def fill : Nat → Code
  | 0 => .skip
  | j+1 => .seq (fill j) (.atom (.load j j))

def output := Code.seq part (.seq (prepare 5) (fill 6))

variable {d : Device} {src len k : Nat} {m data : Store}

theorem pointers (room : Room d src len data) (h1 : m 1 = (src:Int)) (hk : k ≤ 5) :
    Achieves d (prepare k) m (33+17*k) fun n =>
      (∀ i ≤ k, n i = ((src+i:Nat):Int)) ∧ (k < 5 → n 5 = 1) ∧
      ∀ i ≥ 6,n i = m i := by
  obtain ⟨hs,hb,hw,_⟩ := room
  induction k with
  | zero =>
    have ha : Instr.access d.words d.length m (.copy 0 1) := ⟨by omega,by omega⟩
    have hv : (Instr.value d.input m (.copy 0 1)).natAbs ≤ d.limit := by
      simp [Instr.value,h1]; omega
    let x := Ram.set m 0 (m 1)
    have ht : Instr.access d.words d.length x (.const 5 1) := by
      unfold Instr.access;omega
    refine ⟨_,_,.seq (.atom ha hv) (.atom ht (by simp [Instr.value];omega)),by omega,?_⟩
    change (∀ i ≤ 0, Ram.set x 5 1 i = _) ∧ _ ∧ _
    refine ⟨?_,fun _ => set_same ..,?_⟩
    · intro i hi
      have : i=0 := by omega
      subst i
      simp [Ram.set,x,h1]
    · intro i hi
      exact (set_ne x 1 (by omega : i ≠ 5)).trans (set_ne m (m 1) (by omega))
  | succ k ih =>
    obtain ⟨n,t,h,ht,p,u,f⟩ := ih (by omega)
    have ha : Instr.access d.words d.length n (.bin (k+1) .add k 5) :=
      ⟨by omega,by omega,by omega⟩
    have ev : n k+n 5 = ((src+(k+1):Nat):Int) := by
      rw [p _ (Nat.le_refl _),u hk];omega
    have hv : (Instr.value d.input n (.bin (k+1) .add k 5)).natAbs ≤ d.limit := by
      change (n k+n 5).natAbs ≤ _
      rw [ev];omega
    refine ⟨_,_,.seq h (.atom ha hv),by omega,?_,?_,?_⟩
    · intro i hi
      change Ram.set n (k+1) (n k+n 5) i = _
      by_cases e : i=k+1
      · subst i;rw [set_same,ev]
      · exact (set_ne n _ e).trans (p _ (by omega))
    · intro hlt
      exact (set_ne n (n k+n 5) (by omega : 5 ≠ k+1)).trans (u hk)
    · intro i hi
      exact (set_ne n (n k+n 5) (by omega : i ≠ k+1)).trans (f i hi)

theorem load (room : Room d src len data) (pt : ∀ i ≤ 5, m i = ((src+i:Nat):Int))
    (orig : ∀ i < len+6,m (src+i) = data i) (hk : k ≤ 6) :
    Achieves d (fill k) m (1+17*k) fun n =>
      (∀ i < k, n i = data i) ∧ ∀ i ≥ k, n i = m i := by
  obtain ⟨hs,hb,hw,safe⟩ := room
  induction k with
  | zero => exact Achieves.skip ⟨fun i h => (Nat.not_lt_zero _ h).elim,fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨n,t,h,ht,p,f⟩ := ih (by omega)
    have vp := (f k (Nat.le_refl _)).trans (pt k (by omega))
    have eq : n (n k).toNat = data k := by
      rw [vp,Int.toNat_natCast,f _ (by omega),orig k (by omega)]
    have ha : Instr.access d.words d.length n (.load k k) :=
      ⟨by omega,by omega,by omega,by omega⟩
    have hv : (Instr.value d.input n (.load k k)).natAbs ≤ d.limit := by
      change (n (n k).toNat).natAbs ≤ _
      rw [eq]; exact safe k (by omega)
    refine ⟨_,_,.seq h (.atom ha hv),by omega,?_,?_⟩
    · intro i hi
      change Ram.set n k (n (n k).toNat) i = _
      by_cases he : i=k
      · subst i;rw [set_same,eq]
      · exact (set_ne n _ he).trans (p _ (by omega))
    · intro i hi
      exact (set_ne n (n (n k).toNat) (by omega : i ≠ k)).trans (f i (by omega))

theorem finish (room : Room d src len data) (h0 : m 0 = (len:Int))
    (h1 : m 1 = (src:Int)) (init : ∀ i < len+6, m (src+i) = data i) :
    Achieves d output m (260 + 288*len) fun n => ∀ i < len, n i = data i := by
  apply Achieves.le (t := 37+288*len+((33+17*5)+(1+17*6)+1)+1) _ (by omega)
  apply Achieves.seq (all_high room h0 h1 init)
  rintro a ⟨pa,qa,ra⟩
  apply Achieves.seq (u:=1+17*6) (pointers room pa (Nat.le_refl 5))
  rintro b ⟨pb,_,rb⟩
  have hs := room.above
  have qb : ∀ i < len+6, b (src+i) = data i :=
    fun i hi => (rb _ (by omega)).trans (qa i hi)
  apply (load room pb qb (Nat.le_refl 6)).imp
  rintro c ⟨qc,rc⟩ i hi
  by_cases h : i < 6
  · exact qc i h
  · have h6 : 6 ≤ i := by omega
    rw [rc i h6,rb i h6]
    have r := ra (i-6) (by omega)
    rwa [show 6+(i-6)=i by omega] at r

theorem packs {x : Instance} (room : Room d src (4*x.c) data)
    (h0 : m 0 = ((4*x.c:Nat):Int)) (h1 : m 1 = (src:Int))
    (init : ∀ i < 4*x.c+6, m (src+i) = data i) (hans : x.Answers data) :
    Achieves d output m (260 + 288*(4*x.c)) x.Answers := by
  apply (finish room h0 h1 init).imp
  intro n h k
  rw [h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]
  exact hans k

end Word3.Copy
