import BOne.FindRow

/- Adapted from Word3/ResolveRows.lean in W1 for the B1 integer design. -/

/-! Four consecutive words per original target: count, signed sum,
    one-based left index, one-based right index. -/
set_option autoImplicit false
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram

def Rows {n : ℕ} (f : Fin n → Summary) (B : ℕ) (m : Store) :=
  ∀ (j : Fin n) (i : ℕ), i < 4 → m (B+4*j.val+i) = AnswerVector.fields (f j).row i

theorem Rows.keep {n B : ℕ} {f : Fin n → Summary} {m u : Store} (h : Rows f B m)
    (hk : ∀ i, B ≤ i → i < B+4*n → u i = m i) : Rows f B u :=
  fun j i hi => (hk _ (by omega) (by omega)).trans (h j i hi)

def physical {n : ℕ} (f : Fin n → Summary) (t : Fin (4*n)) :=
  AnswerVector.fields (f ⟨t.val/4,by omega⟩).row (t.val%4)

theorem physical_rows {n B : ℕ} {f : Fin n → Summary} {m : Store}
    (h : Fill.Installed m B (physical f)) : Rows f B m := by
  intro j i hi
  have hv := h ⟨4*j.val+i,by omega⟩
  simp only [physical,show (4*j.val+i)/4 = j.val by omega,show (4*j.val+i)%4=i by omega,
    ←Nat.add_assoc] at hv
  exact hv

variable {X : Type} {C : Context X} {L N B : X → ℕ}
  {f : (x : X) → Fin (N x) → Summary}

def RowScan (C : Context X) (L N : X → ℕ) (f : (x : X) → Fin (N x) → Summary) :=
  ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
    ∀ j : (y : Y) → Fin (N (π y)), NatFast E (fun y => (j y).val) →
      Scan E (fun y => L (π y)) (fun y => f (π y) (j y))

def Written (C : Context X) (B : X → ℕ) {N : X → ℕ}
    (f : (x : X) → Fin (N x) → Summary) : Goal X :=
  fun x D m y => C.ready x D y ∧ Fill.Frame C B (fun x => 4*N x) x m y ∧ Rows (f x) (B x) y

theorem write (h : RowScan C L N f) (hb : NatFast C B) (hn : NatFast C N)
    (free : Fill.Free C B (fun x => 4*N x)) :
    Does C (fun x => 4*N x*(L x+1)) (Written C B f) := by
  let F := fun x => physical (f x)
  let T := Fill.tour free F
  have e := Fill.inside free F
  have hh := (NatFast.const C 4).mul hn
  have i := T.index hh.word
  have key := i.div (NatFast.const _ 4)
  have field := i.mod (NatFast.const _ 4) (fun _ => by decide)
  let j := fun t : Tour.Index (fun x => 4*N x) =>
    (⟨t.1.2.val/4,by have : t.1.2.val < 4*N t.1.1 := t.1.2.isLt; omega⟩ : Fin (N t.1.1))
  have hf := (h e j key).read field
  apply (Fill.generate (f:=F) (L:=L) free hb hh hf).imp
  exact fun _ u => ⟨u.1,u.2.1,physical_rows u.2.2⟩

theorem Rows.data {n B : ℕ} {f : Fin n → Summary} {m : Store} (h : Rows f B m)
    (j : Fin n) :
    m (B+4*j.val) = (f j).total.1 ∧ m (B+4*j.val+1) = (f j).total.2 ∧
    m (B+4*j.val+2) = ref (f j) false ∧ m (B+4*j.val+3) = ref (f j) true :=
  ⟨h j 0 (by decide),h j 1 (by decide),h j 2 (by decide),h j 3 (by decide)⟩

end BOne.Resolve
