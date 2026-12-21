import Word3.ResolveChain
import Word3.Select
import Word3.AnswerVector

/-!
A contribution to one original target. The two integer fields add,
while the first available witness is retained. Nonnegativity of every
count is essential even when the second field is signed.
-/
set_option autoImplicit false
namespace Word3.Resolve
open Ram Carry Accounting

abbrev Ref := ℤ × ℤ

structure Summary where
  total : ℤ × ℤ
  hit : Option Ref

def origin (x : Instance) (j : Fin x.c) (v : Ref) : Prop :=
  ∃ a b, x.A a + x.B b = x.C j ∧ v.1 = (a.val:ℤ)+1 ∧ v.2 = (b.val:ℤ)+1

structure Sound (x : Instance) (j : Fin x.c) (r : Summary) : Prop where
  nonneg : 0 ≤ r.total.1
  positive : r.hit.isSome = true ↔ 0 < r.total.1
  witness : ∀ v, r.hit = some v → origin x j v

def Summary.join (s t : Summary) : Summary :=
  ⟨s.total+t.total,s.hit.orElse (fun _ => t.hit)⟩

def Summary.row (s : Summary) : Select.Row :=
  ⟨s.total.1,s.total.2,pick Prod.fst s.hit,pick Prod.snd s.hit⟩

def Summary.merge {n : ℕ} (f : Fin n → Summary) : Summary :=
  ⟨∑ i, (f i).total, first (fun i => (f i).hit)⟩

variable {x : Instance} {j : Fin x.c} {s t : Summary}

theorem Sound.join (hs : Sound x j s) (ht : Sound x j t) : Sound x j (s.join t) := by
  have hp := hs.nonneg
  have hq := ht.nonneg
  have he := hs.positive
  have hf := ht.positive
  refine ⟨add_nonneg hp hq,?_,?_⟩
  · cases e : s.hit <;> cases e' : t.hit <;>
      simp [Summary.join,e,e'] at he hf ⊢ <;> omega
  · intro v hv
    cases e : s.hit with
    | none =>
      exact ht.witness v (by simpa [Summary.join,e] using hv)
    | some a =>
      exact hs.witness _ (by simpa [Summary.join,e] using hv)

theorem first_some {A : Type} {n : ℕ} {f : Fin n → Option A} :
    (first f).isSome = true ↔ ∃ i, (f i).isSome = true := by
  simp [first]

theorem first_sound {A : Type} {n : ℕ} {f : Fin n → Option A} {a : A}
    (h : first f = some a) : ∃ i, f i = some a := by
  obtain ⟨i,_,e⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨i,e⟩

theorem positive_sum {n : ℕ} {f : Fin n → ℤ} (h : ∀ i, 0 ≤ f i) :
    0 < ∑ i, f i ↔ ∃ i, 0 < f i := by
  constructor
  · intro hv
    by_contra! he
    have ht := Finset.sum_nonpos (s:=Finset.univ) (f:=f) (fun i _ => he i)
    omega
  rintro ⟨i,hi⟩
  exact Finset.sum_pos' (fun i _ => h i) ⟨i,Finset.mem_univ i,hi⟩

theorem Sound.merge {n : ℕ} {f : Fin n → Summary} (h : ∀ i, Sound x j (f i)) :
    Sound x j (Summary.merge f) := by
  constructor <;> simp only [Summary.merge,Prod.fst_sum]
  · exact Finset.sum_nonneg (fun i _ => (h i).nonneg)
  · rw [first_some,positive_sum (fun i => (h i).nonneg)]
    exact exists_congr (fun i => (h i).positive)
  · intro v hv
    obtain ⟨i,hi⟩ := first_sound hv
    exact (h i).witness _ hi

theorem Sound.row (h : Sound x j s)
    (ht : s.total = (((x.pairs j).length:ℤ), x.weighted j)) :
    Select.row x j s.row := by
  have he := h.positive
  rw [ht] at he
  refine ⟨congrArg Prod.fst ht,congrArg Prod.snd ht,?_⟩
  split
  · rename_i hz
    rw [hz] at he
    cases hv : s.hit <;> simp [hv,Summary.row,pick] at he ⊢
  · rename_i hz
    have hh := he.mpr (by simpa using (List.length_pos_iff.mpr hz))
    cases hv : s.hit with
    | none => simp [hv] at hh
    | some v =>
      obtain ⟨a,b,ha,hb,hc⟩ := h.witness _ hv
      exact ⟨a,b,ha,by simp [Summary.row,pick,hv,hb],by simp [Summary.row,pick,hv,hc]⟩

end Word3.Resolve
