import Word3.RankPartition
import Word3.RankRawRows

/-! Dense tables for the joint key: two words per (old local identifier,
new residue). The odd word is read only for a nonempty bucket. -/

namespace Word3.Rank.Partition
open Word3.Ram Finset
variable {A : Type} {s : Finset A} {key : A → ℕ} {p N n P i j b : ℕ} {m u v : Store}

def freq (s : Finset A) (key : A → ℕ) (j : ℕ) := (fiber s key j).card

theorem freq_le (s : Finset A) (key : A → ℕ) (j : ℕ) : freq s key j ≤ s.card :=
  card_filter_le _ _

theorem freq_pos : 0 < freq s key j ↔ j ∈ s.image key := by
  rw [freq,card_pos]
  exact ⟨fun ⟨a,ha⟩ => mem_image.mpr ⟨a,mem_filter.mp ha⟩,
    fun hj => by obtain ⟨a,ha,he⟩ := mem_image.mp hj;exact ⟨a,mem_filter.mpr ⟨ha,he⟩⟩⟩

theorem freq_insert [DecidableEq A] {a : A} (ha : a ∉ s) (key : A → ℕ) (j : ℕ) :
    freq (insert a s) key j = freq s key j + if key a = j then 1 else 0 := by
  simp only [freq,fiber,card_filter,sum_insert ha]
  exact Nat.add_comm _ _

def slot (b j : ℕ) := b+2*j

def stored (m : Store) (b P : ℕ) (s : Finset A) (key : A → ℕ) (R : ℕ → ℕ) : Prop :=
  ∀ j < P, m (slot b j) = ↑(freq s key j) ∧
    (j ∈ s.image key → m (slot b j + 1) = ↑(R j))

def data (m : Store) (base : ℕ) (xs : List A) (key : A → ℕ) : Prop :=
  ∀ i : Fin xs.length, m (base+i.val) = ↑(key (xs.get i))

theorem data_cons {xs : List A} {x : A} :
    data m b (x::xs) key ↔ m b = ↑(key x) ∧ data m (b+1) xs key := by
  constructor
  · intro h
    refine ⟨by simpa using h 0,?_⟩
    intro i
    rw [show b+1+i.val = b+i.succ.val by simp;omega]
    exact h i.succ
  · rintro ⟨hx,hxs⟩ i
    cases i using Fin.cases with
    | zero => simpa
    | succ i =>
      rw [show b+i.succ.val = b+1+i.val by simp;omega]
      exact hxs i

theorem data_move {xs : List A} (hd : data m b xs key)
    (h : ∀ i, b ≤ i → i < b+xs.length → u i = m i) :
    data u b xs key := fun i => (h _ (by omega) (by omega)).trans (hd i)

def preserve (m u : Store) := ∀ i, 5 ≤ i → i < 14 → u i = m i

theorem preserve.trans (h : preserve m u) (h' : preserve u v) : preserve m v :=
  fun i h₁ h₂ => (h' i h₁ h₂).trans (h i h₁ h₂)

def sameExcept (m u : Store) (b o : ℕ) :=
  ∀ i, 22 ≤ i → i ≠ b → i ≠ b+1 → i ≠ o → u i = m i

theorem stored_update [DecidableEq A] {a : A} (ha : a ∉ s) (hb : 22 ≤ b)
    {o : ℕ} (ho : b+2*P ≤ o) {R : ℕ → ℕ}
    (h : stored m b P s key R) (g : sameExcept m u (slot b (key a)) o)
    (hc : u (slot b (key a)) = ↑(freq s key (key a)+1))
    (hr : u (slot b (key a)+1) = ↑(indexNext (s.image key) R (key a) n (key a))) :
    stored u b P (insert a s) key (indexNext (s.image key) R (key a) n) := by
  intro j hj
  rw [freq_insert ha]
  by_cases he : key a = j
  · subst j
    exact ⟨by simpa using hc,fun _ => hr⟩
  obtain ⟨h₀,h₁⟩ := h j hj
  have hji : slot b (key a) ≠ slot b j := by unfold slot;omega
  rw [ite_eq_right he,Nat.add_zero]
  constructor
  · exact (g _ (by unfold slot;omega) hji.symm (by unfold slot;omega) (by unfold slot;omega)).trans h₀
  intro hmem
  rw [image_insert] at hmem
  have old := (mem_insert.mp hmem).resolve_left (Ne.symm he)
  have hj' : indexNext (s.image key) R (key a) n j = R j := by
    unfold indexNext
    split
    · rfl
    · exact Function.update_of_ne (Ne.symm he) _ _
  rw [hj']
  exact (g _ (by unfold slot;omega) (by unfold slot;omega) (by unfold slot;omega)
    (by unfold slot;omega)).trans (h₁ old)

end Word3.Rank.Partition
