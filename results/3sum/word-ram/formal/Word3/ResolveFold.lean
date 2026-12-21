import Word3.Fill
import Word3.SeriesSum
import Word3.ZeroBounds

/-! Signed totals and first-success scans on the actual RAM. -/
set_option autoImplicit false
namespace Word3.Resolve
open Word3.Ram Word3.Ram.Counter
variable {X : Type} {C : Context X} {N : X → ℕ}
    {f : (x : X) → Fin (N x) → ℤ}

theorem local_word (hf : Fill.Local C N f) (hn : NatFast C N) :
    ∃ j, ∀ x i, (f x i).natAbs ≤ (C.n x+2)^j := by
  let V := fun (_ : X) (_ : ℕ) => (0:ℤ)
  have h := hf (down C N V C.first le_rfl) Sigma.snd (index hn.word V C.first le_rfl)
  obtain ⟨j,hj⟩ := h.word
  exact ⟨j,fun x i => hj ⟨x,i⟩⟩

theorem signed_sum (hn : NatFast C N) (hf : Fill.Local C N f) :
    Linear C N (fun x => ∑ i, f x i) := by
  obtain ⟨a,ha⟩ := local_word hf hn
  obtain ⟨b,hb⟩ := hn.word
  have hbound : Held C.n N (suffix f) := by
    refine ⟨b+a,?_⟩
    intro x i _
    have h := Zero.sum_bound (s:=Finset.univ)
      (f:=fun j : Fin (N x) => if i ≤ j.val then f x j else 0)
      (C:=(C.n x+2)^a) (fun j _ => by split; exact ha x j;exact Nat.zero_le _)
    rw [Finset.card_univ,Fintype.card_fin] at h
    exact h.trans (times_bound (hb x) le_rfl)
  have t : Linear C N (fun x => suffix f x 0) := by
    apply Linear.fold hn hbound
    · apply (Fast.const _ 0).change
      intro x
      exact (Finset.sum_eq_zero fun j _ => ite_eq_right (Nat.not_le.mpr j.isLt)).symm
    intro j hj
    have u := hf (down C N (suffix f) j hj) Sigma.snd (index hn.word (suffix f) j hj)
    exact ((acc hbound j hj).add u).change fun _ => (suffix_step _ _ _).symm
  simpa [suffix] using t

def first {A : Type} {n : ℕ} (probe : Fin n → Option A) :=
  (List.finRange n).findSome? probe

def pick {A : Type} (get : A → ℤ) (z : Option A) : ℤ := (z.map get).getD 0

def suffixHit {A : Type} {n : ℕ} (probe : Fin n → Option A) (i : ℕ) :=
  ((List.finRange n).drop i).findSome? probe

theorem hit_step {A : Type} {n : ℕ} (probe : Fin n → Option A) (get : A → ℤ)
    (i : Fin n) :
    pick get (suffixHit probe i.val) =
      if (probe i).isSome then pick get (probe i) else pick get (suffixHit probe (i.val+1)) := by
  have hi : i.val < (List.finRange n).length := by simp
  unfold suffixHit
  rw [List.drop_eq_getElem_cons hi,List.getElem_finRange]
  have he : Fin.cast (List.length_finRange (n:=n)) ⟨i.val,hi⟩ = i := Fin.ext rfl
  rw [he]
  cases hv : probe i <;> simp [hv]

variable {A : X → Type} {probe : (x : X) → Fin (N x) → Option (A x)}
    {get : (x : X) → A x → ℤ}

theorem search (hn : NatFast C N)
    (test : Fill.Local C N (fun x i => ((probe x i).isSome.toNat:ℤ)))
    (read : Fill.Local C N (fun x i => pick (get x) (probe x i))) :
    Linear C N (fun x => pick (get x) (first (probe x))) := by
  let V := fun x i => pick (get x) (suffixHit (probe x) i)
  obtain ⟨a,ha⟩ := local_word (f:=fun x i => pick (get x) (probe x i)) read hn
  have hbound : Held C.n N V := by
    refine ⟨a,?_⟩
    intro x i _
    unfold V
    cases e : suffixHit (probe x) i with
    | none => exact Nat.zero_le _
    | some b =>
      obtain ⟨j,_,hj⟩ := List.exists_of_findSome?_eq_some e
      exact (congrArg (fun w => (pick (get x) w).natAbs) hj) ▸ ha x j
  have t : Linear C N (fun x => V x 0) := by
    apply Linear.fold hn hbound
    · apply (Fast.const C 0).change
      intro x
      have h : (List.finRange (N x)).drop (N x) = [] := List.drop_eq_nil_of_le (by simp)
      simp [V,pick,suffixHit,h]
    intro j hj
    let E := env C N V j hj
    have e := down C N V j hj
    have i := index hn.word V j hj
    have z : Tests E (fun y => (probe y.1 y.2).isSome = true) := by
      apply Fast.change (test e Sigma.snd i)
      intro y
      cases hv : probe y.1 y.2 <;> simp [hv,boolNat]
    exact (Fast.ite z (read e Sigma.snd i) (acc hbound j hj)).change (fun y =>
      (hit_step (probe y.1) (get y.1) y.2).symm)
  simpa [V,suffixHit,first] using t

end Word3.Resolve
