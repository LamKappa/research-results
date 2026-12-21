import Word3.RankTypeLoop

/-! Extract k base-d coordinates and reject any non-increasing tuple.
Registers 45, 46 and 48 hold the dimension, ordinal and one. -/

namespace Word3.Rank.BinData
open Word3.Ram DotRam
variable {d k s w t u f : ℕ} {m : Store}

def Ordered (z : Fin k → Fin d) (u : ℕ) := StrictMono z ∧ ∀ i, (z i).val < u

theorem ordered_last (z : Fin (k+1) → Fin d) (u : ℕ) :
    Ordered z u ↔ (z (Fin.last k)).val < u ∧
      Ordered (fun i : Fin k => z i.castSucc) (z (Fin.last k)).val := by
  constructor
  · rintro ⟨h,g⟩
    exact ⟨g _,fun _ _ he => h (Fin.castSucc_lt_castSucc_iff.mpr he),
      fun i => h (Fin.castSucc_lt_last i)⟩
  · rintro ⟨g,h,h'⟩
    constructor
    · intro i j he
      cases i using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _) he).elim
      | cast i =>
        cases j using Fin.lastCases with
        | last => exact h' i
        | cast j => exact h (Fin.castSucc_lt_castSucc_iff.mp he)
    intro i
    cases i using Fin.lastCases with
    | last => exact g
    | cast i => exact (h' i).trans g

theorem ordered_digits (hd : 0 < d) (k t u : ℕ) :
    Ordered (digits hd (k+1) t) u ↔ t%d < u ∧ Ordered (digits hd k (t/d)) (t%d) := by
  rw [ordered_last,digits_last]
  have he : (fun i : Fin k => digits hd (k+1) t i.castSucc) = digits hd k (t/d) :=
    funext (digits_init hd t)
  rw [he]

def pop (k : ℕ) : Code :=
  Raw.next (.bin (60+k) .mod 54 45) <|
  Raw.next (.bin 54 .div 54 45) <|
  Raw.next (.bin 58 .lt (60+k) 56) <|
  Raw.next (.bin 55 .mul 55 58) <|
  .atom (.copy 56 (60+k))

def decode : ℕ → Code
  | 0 => .skip
  | k+1 => .seq (pop k) (decode k)

def inspect (k : ℕ) : Code :=
  Raw.next (.copy 54 46) <|
  Raw.next (.copy 55 48) <|
  Raw.next (.copy 56 45) <| decode k

def stepFlag (f x u : ℕ) := f * if x < u then 1 else 0

theorem pop_run (I : Store) (r : ℕ) (hs : s ≤ w) (hk : 60+k < s) (hd : 0 < d)
    (ht : t ≤ w) (hf : f ≤ 1) (m45 : m 45 = d) (m54 : m 54 = t)
    (m55 : m 55 = f) (m56 : m 56 = u) :
    ∃ out, Run I r s w (pop k) m out 84 ∧ out 54 = ↑(t/d) ∧
      out 55 = ↑(stepFlag f (t%d) u) ∧ out 56 = ↑(t%d) ∧ out (60+k) = ↑(t%d) ∧
      ∀ i, i < 54 ∨ 60+k < i → out i = m i := by
  let bit := if t%d < u then 1 else (0:ℕ)
  let m₁ := set m (60+k) (↑(t%d) : ℤ)
  let m₂ := set m₁ 54 (↑(t/d) : ℤ)
  let m₃ := set m₂ 58 bit
  let m₄ := set m₃ 55 (↑(f*bit) : ℤ)
  let m₅ := set m₄ 56 (↑(t%d) : ℤ)
  have hb : bit ≤ 1 := by unfold bit;split <;> omega
  have hval := (Nat.mod_le t d).trans ht
  have r₁ : Run I r s w (.atom (.bin (60+k) .mod 54 45)) m m₁ 16 :=
    atom_value (i := .bin (60+k) .mod 54 45) (z := ↑(t%d))
      (by simp [Instr.access];omega) (by simp [Instr.value,Op.eval,m54,m45,hd.ne'])
      (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.bin 54 .div 54 45)) m₁ m₂ 16 :=
    atom_value (i := .bin 54 .div 54 45) (z := ↑(t/d))
      (by simp [Instr.access];omega)
      (by rw [Instr.value,show m₁ 54 = t from (set_ne _ _ (by omega)).trans m54,
         show m₁ 45 = d from (set_ne _ _ (by omega)).trans m45]
          simp [Op.eval,hd.ne'])
      (by rw [Int.natAbs_natCast];exact (Nat.div_le_self _ _).trans ht)
  have htop : m₂ (60+k) = ↑(t%d) := (set_ne _ _ (by omega)).trans (set_same _ _ _)
  have upper : m₂ 56 = u := (set_ne _ _ (by decide)).trans ((set_ne _ _ (by omega)).trans m56)
  have r₃ : Run I r s w (.atom (.bin 58 .lt (60+k) 56)) m₂ m₃ 16 :=
    atom_value (i := .bin 58 .lt (60+k) 56) (z := ↑bit) (by simp [Instr.access];omega)
      (by simp only [Instr.value,htop,upper,Op.eval,Int.ofNat_lt,bit,Nat.cast_ite,Nat.cast_one,Nat.cast_zero])
      (by rw [Int.natAbs_natCast];omega)
  have hflag : m₃ 55 = f := (set_ne _ _ (by decide)).trans
    ((set_ne _ _ (by decide)).trans ((set_ne _ _ (by omega)).trans m55))
  have r₄ : Run I r s w (.atom (.bin 55 .mul 55 58)) m₃ m₄ 16 :=
    atom_value (i := .bin 55 .mul 55 58) (z := ↑(f*bit))
      (by simp [Instr.access];omega)
      (by rw [Instr.value,hflag,Op.eval,show m₃ 58 = bit from set_same _ _ _,Int.natCast_mul])
      (by rw [Int.natAbs_natCast];have := Nat.mul_le_mul hf hb;omega)
  have h4 : m₄ (60+k) = ↑(t%d) := (set_ne _ _ (by omega)).trans
    ((set_ne _ _ (by omega)).trans htop)
  have r₅ : Run I r s w (.atom (.copy 56 (60+k))) m₄ m₅ 16 :=
    atom_value (i := .copy 56 (60+k)) (z := ↑(t%d))
      (by simp [Instr.access];omega) h4 (by rw [Int.natAbs_natCast];omega)
  exact ⟨m₅,.seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ r₅))),
    (set_ne _ _ (by decide)).trans ((set_ne _ _ (by decide)).trans
      ((set_ne _ _ (by decide)).trans (set_same _ _ _))),
    (set_ne _ _ (by decide)).trans (set_same _ _ _),set_same _ _ _,
    (set_ne _ _ (by omega)).trans h4,fun i hi =>
      (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans
       ((set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)))))⟩

theorem decode_run (I : Store) (r : ℕ) (hs : s ≤ w) (hk : 60+k ≤ s) (hd : 0 < d)
    (ht : t ≤ w) (hf : f ≤ 1) (m45 : m 45 = d) (m54 : m 54 = t)
    (m55 : m 55 = f) (m56 : m 56 = u) :
    ∃ out, Run I r s w (decode k) m out (k*85+1) ∧
      (out 55 ≠ 0 ↔ f ≠ 0 ∧ Ordered (digits hd k t) u) ∧
      Coordinates out 60 (digits hd k t) ∧
      ∀ i, i < 54 ∨ 60+k ≤ i → out i = m i := by
  induction k generalizing t u f m with
  | zero =>
    refine ⟨m,.skip,?_,fun i => i.elim0,fun _ _ => rfl⟩
    have ho : Ordered (digits hd 0 t) u := ⟨fun {i} => i.elim0,fun i => i.elim0⟩
    simp [m55,ho]
  | succ k ih =>
    obtain ⟨v,rr,h54,h55,h56,hlast,hkeep⟩ :=
      pop_run I r hs (show 60+k < s by omega) hd ht hf m45 m54 m55 m56
    have hflag : stepFlag f (t%d) u ≤ 1 := by unfold stepFlag;split <;> simp [hf]
    obtain ⟨out,run,pass,coords,keep⟩ := ih (by omega) ((Nat.div_le_self _ _).trans ht)
      hflag ((hkeep _ (Or.inl (by decide))).trans m45) h54 h55 h56
    rw [show k.succ*85+1 = 84+(k*85+1)+1 by omega]
    refine ⟨_,.seq rr run,?_,?_,fun i hi => (keep _ (by omega)).trans (hkeep _ (by omega))⟩
    · rw [pass,ordered_digits,stepFlag]
      split <;> rename_i he <;> simp [he]
    intro i
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.val_last,digits_last]
      exact (keep _ (by omega)).trans hlast
    | cast i => rw [digits_init,Fin.val_castSucc]; exact coords i

theorem inspect_run (I : Store) (r : ℕ) (hs : s ≤ w) (hk : 60+k ≤ s) (hd : 0 < d)
    (ht : t ≤ w) (hw : d ≤ w) (m45 : m 45 = d) (m46 : m 46 = t) (m48 : m 48 = 1) :
    ∃ out, Run I r s w (inspect k) m out (k*85+52) ∧
      (out 55 ≠ 0 ↔ StrictMono (digits hd k t)) ∧
      Coordinates out 60 (digits hd k t) ∧ ∀ i, i < 54 ∨ 60+k ≤ i → out i = m i := by
  let u := set m 54 t
  let v := set u 55 1
  let z := set v 56 d
  have r₁ : Run I r s w (.atom (.copy 54 46)) m u 16 :=
    atom_value (i := .copy 54 46) (z := ↑t) (by simp [Instr.access];omega)
      m46 (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.copy 55 48)) u v 16 :=
    atom_value (i := .copy 55 48) (z := 1) (by simp [Instr.access];omega)
      ((set_ne _ _ (by decide)).trans m48) (by simp;omega)
  have r₃ : Run I r s w (.atom (.copy 56 45)) v z 16 :=
    atom_value (i := .copy 56 45) (z := ↑d) (by simp [Instr.access];omega)
      ((set_ne _ _ (by decide)).trans ((set_ne _ _ (by decide)).trans m45))
      (by rw [Int.natAbs_natCast];omega)
  have stable (i) (hi : i < 54 ∨ 60+k ≤ i) : z i = m i :=
    (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)))
  obtain ⟨out,run,he,hv,hf⟩ := decode_run (m := z) (f := 1) (u := d) I r hs hk hd ht le_rfl
    ((stable _ (Or.inl (by decide))).trans m45) (by simp [z,v,u,Ram.set]) (by simp [z,v,Ram.set]) (set_same _ _ _)
  have rr := Run.seq r₁ (Run.seq r₂ (Run.seq r₃ run))
  rw [show k*85+52 = 16+(16+(16+(k*85+1)+1)+1)+1 by omega]
  refine ⟨out,rr,?_,hv,fun i hi => (hf _ hi).trans (stable _ hi)⟩
  rw [he,Ordered]
  simp

end Word3.Rank.BinData
