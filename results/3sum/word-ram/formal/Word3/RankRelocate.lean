import Word3.RankRam

/-!
Preserve the outer loop's registers while invoking a subprogram compiled for
addresses beginning at zero. Registers 0 and 1 perform address translation.
Indirect loads and stores are charged an explicit additional sequence.
The read-only input tape is not relocated.
-/

namespace Word3.Rank.Relocate
open Word3.Ram

def view (q : ℕ) (u : Store) : Store := fun i => u (q+i)
def saved (q : ℕ) (u v : Store) := ∀ i, 2 ≤ i → i < q → v i = u i

def address (q i : ℕ) : Code :=
  .seq (.atom (.const 0 q)) (.atom (.bin 1 .add 0 (q+i)))

def instr (q : ℕ) : Instr → Code
  | .const i z => .atom (.const (q+i) z)
  | .copy i j => .atom (.copy (q+i) (q+j))
  | .input i j => .atom (.input (q+i) (q+j))
  | .bin i op j k => .atom (.bin (q+i) op (q+j) (q+k))
  | .load i j => .seq (address q j) (.atom (.load (q+i) 1))
  | .store i j => .seq (address q i) (.atom (.store 1 (q+j)))

def code (q : ℕ) : Code → Code
  | .skip => .skip
  | .atom i => instr q i
  | .seq a b => .seq (code q a) (code q b)
  | .test i a b => .test (q+i) (code q a) (code q b)
  | .loop i a => .loop (q+i) (code q a)

variable {q a s r w s' w' t : ℕ} {I m u v z : Store}

theorem saved.trans (h₁ : saved q u v) (h₂ : saved q v z) : saved q u z :=
  fun _ hi hj => (h₂ _ hi hj).trans (h₁ _ hi hj)

theorem read_view (h : view q u = m) (i : ℕ) : u (q+i) = m i := congrFun h i

theorem write_view (h : view q u = m) (a : ℕ) (x : ℤ) :
    view q (set u (q+a) x) = set m a x := by
  funext i
  by_cases hi : i = a
  · subst i
    simp [view]
  · rw [view,set_ne _ _ (by omega),set_ne _ _ hi,read_view h]

theorem address_run (I : Store) (r : ℕ) (hq : 2 ≤ q) (hs : q+s ≤ s')
    (hw : s' ≤ w') (hi : a < s) (haddr : 0 ≤ m a) (hmax : (m a).toNat < s)
    (h : view q u = m) :
    ∃ v, Run I r s' w' (address q a) u v 33 ∧ view q v = m ∧ saved q u v ∧
      v 1 = ↑(q+(m a).toNat) := by
  let m₁ := set u 0 q
  let m₂ := set m₁ 1 (↑(q+(m a).toNat) : ℤ)
  have r₁ : Run I r s' w' (.atom (.const 0 q)) u m₁ 16 :=
    DotRam.atom_value (i := .const 0 q) (z := ↑q) (by simp [Instr.access];omega) rfl
      (by rw [Int.natAbs_natCast];omega)
  have hv : m₁ (q+a) = m a :=
    (set_ne _ _ (by omega)).trans (read_view h _)
  have r₂ : Run I r s' w' (.atom (.bin 1 .add 0 (q+a))) m₁ m₂ 16 :=
    DotRam.atom_value (i := .bin 1 .add 0 (q+a)) (z := ↑(q+(m a).toNat))
      (by simp [Instr.access];omega)
      (by rw [Instr.value,hv,Op.eval,Int.natCast_add,Int.toNat_of_nonneg haddr]
          exact congrArg (· + m a) (set_same _ _ _))
      (by rw [Int.natAbs_natCast];omega)
  have he (i) (h₂ : 2 ≤ i) : m₂ i = u i := (set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))
  exact ⟨m₂,.seq r₁ r₂,funext fun i => (he _ (by omega : 2 ≤ q+i)).trans
    (read_view h i),fun _ hi _ => he _ hi,set_same _ _ _⟩

theorem atom_run {op : Instr} (hq : 2 ≤ q) (hs : q+s ≤ s') (hw : s' ≤ w') (hW : w ≤ w')
    (h : view q u = m) (hacc : op.access s r m) (hz : (op.value I m).natAbs ≤ w) :
    ∃ out t, Run I r s' w' (instr q op) u out t ∧ t ≤ 4*16 ∧
      view q out = op.step I m ∧ saved q u out := by
  have standard (op' : Instr) (he : instr q op = .atom op')
      (ha : op'.access s' r u) (hv : op'.value I u = op.value I m)
      (hd : op'.dest u = q+op.dest m) :
      ∃ out t, Run I r s' w' (instr q op) u out t ∧ t ≤ 4*16 ∧
        view q out = op.step I m ∧ saved q u out := by
    rw [he]
    have hr := DotRam.atom_value ha hv (hz.trans hW)
    rw [hd] at hr
    exact ⟨_,_,hr,by decide,write_view h _ _,fun i _ hi => set_ne _ _ (by omega)⟩
  cases op with
  | const i c =>
    exact standard (.const (q+i) c) rfl (by simp only [Instr.access] at *;omega) rfl rfl
  | copy i j =>
    exact standard (.copy (q+i) (q+j)) rfl (by simp only [Instr.access] at *;omega)
      (read_view h j) rfl
  | input i j =>
    exact standard (.input (q+i) (q+j)) rfl
      (by simp only [Instr.access,read_view h] at *;omega)
      (by rw [Instr.value,Instr.value,read_view h]) rfl
  | bin i op j k =>
    exact standard (.bin (q+i) op (q+j) (q+k)) rfl
      (by simp only [Instr.access] at *;omega)
      (by rw [Instr.value,Instr.value,read_view h,read_view h]) rfl
  | load i j =>
    obtain ⟨hi,hj,hn,hj'⟩ := hacc
    obtain ⟨v,hr,hv,hf,hv₁⟩ := address_run I r hq hs hw hj hn hj' h
    have ha : (Instr.load (q+i) 1).access s' r v := by
      simp [Instr.access,hv₁];omega
    have he : (Instr.load (q+i) 1).value I v = (Instr.load i j).value I m := by
      rw [Instr.value,hv₁,Int.toNat_natCast,read_view hv]
      rfl
    have rr := DotRam.atom_value ha he (hz.trans hW)
    exact ⟨_,_,.seq hr rr,by decide,write_view hv i _,
      hf.trans (fun a _ ha => set_ne _ _ (show a ≠ q+i by omega))⟩
  | store i j =>
    obtain ⟨hi,hj,hn,hi'⟩ := hacc
    obtain ⟨v,hr,hv,hf,hv₁⟩ := address_run I r hq hs hw hi hn hi' h
    have ha : (Instr.store 1 (q+j)).access s' r v := by
      simp [Instr.access,hv₁];omega
    have he : (Instr.store 1 (q+j)).value I v = (Instr.store i j).value I m :=
      read_view hv j
    have rr := DotRam.atom_value ha he (hz.trans hW)
    rw [Instr.dest,hv₁, Int.toNat_natCast] at rr
    exact ⟨_,_,.seq hr rr,by decide,write_view hv _ _,
      hf.trans (fun a _ ha => set_ne _ _ (by omega))⟩


theorem simulate {c : Code} (hq : 2 ≤ q) (hs : q+s ≤ s') (hw : s' ≤ w') (hW : w ≤ w')
    (orig : Run I r s w c m v t) (h : view q u = m) :
    ∃ out t', Run I r s' w' (code q c) u out t' ∧ t' ≤ 4*t ∧
      view q out = v ∧ saved q u out := by
  induction orig generalizing u with
  | skip => exact ⟨_,_,.skip,by decide,h,fun _ _ _ => rfl⟩
  | atom hacc hz => exact atom_run hq hs hw hW h hacc hz
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨u₁,t₁,r₁,ht₁,h₁,hf₁⟩ := ih₁ h
    obtain ⟨u₂,t₂,r₂,ht₂,h₂,hf₂⟩ := ih₂ h₁
    exact ⟨_,_,.seq r₁ r₂,by omega,h₂,hf₁.trans hf₂⟩
  | @test j a b m v t hslot run ih =>
    obtain ⟨u₁,t₁,r₁,ht₁,h₁,hf⟩ := ih h
    have run' : Run I r s' w' (.test (q+j) (code q a) (code q b)) u u₁ (t₁+3) := by
      apply Run.test (by omega)
      rw [read_view h]
      split <;> rename_i h0 <;> simpa [h0] using r₁
    exact ⟨_,_,run',by omega,h₁,hf⟩
  | @stop j a m hslot hz =>
    exact ⟨_,_,.stop (by omega) ((read_view h j).trans hz),by decide,h,fun _ _ _ => rfl⟩
  | @next j a m x y t z hslot hn _ _ ih₁ ih₂ =>
    obtain ⟨u₁,t₁,r₁,ht₁,h₁,hf₁⟩ := ih₁ h
    obtain ⟨u₂,t₂,r₂,ht₂,h₂,hf₂⟩ := ih₂ h₁
    have hn' : u (q+j) ≠ 0 := by rw [read_view h];exact hn
    exact ⟨_,_,.next (by omega) hn' r₁ r₂,by omega,h₂,hf₁.trans hf₂⟩

end Word3.Rank.Relocate
