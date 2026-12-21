import Word3.StreamEmit

namespace Word3.Stream.Meta
open Word3.Ram Word3.Kron

variable {D : Device} {m n : Store} {i j a b c o R d Y Z e p : ℕ}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem fields_header (h : Stored 29 fields (powers i j a b c o R d Y Z e) m) :
    Headers (packedPorts i j a b c o R d Y Z e) i j a b c o R d Y Z e m := by
  have hv (r : ℕ) (hr : r < 68) := h r (by rwa [fields_length])
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact ⟨hv 0 (by decide),
      hv 1 (by decide),
      hv 2 (by decide),
      hv 3 (by decide),
      hv 4 (by decide),
      hv 5 (by decide),
      hv 6 (by decide),
      hv 7 (by decide)⟩
  · exact ⟨hv 8 (by decide),
      hv 9 (by decide),
      hv 10 (by decide),
      hv 11 (by decide),
      hv 12 (by decide),
      hv 13 (by decide),
      hv 14 (by decide),
      hv 15 (by decide)⟩
  · exact ⟨hv 16 (by decide),
      hv 17 (by decide),
      hv 18 (by decide),
      hv 19 (by decide),
      hv 20 (by decide),
      hv 21 (by decide),
      hv 22 (by decide),
      hv 23 (by decide)⟩
  · exact ⟨hv 24 (by decide),
      hv 25 (by decide),
      hv 26 (by decide),
      hv 27 (by decide),
      hv 28 (by decide),
      hv 29 (by decide),
      hv 30 (by decide),
      hv 31 (by decide)⟩
  · exact ⟨hv 32 (by decide),
      hv 33 (by decide),
      hv 34 (by decide),
      hv 35 (by decide),
      hv 36 (by decide),
      hv 37 (by decide),
      hv 38 (by decide),
      hv 39 (by decide)⟩
  · exact ⟨hv 40 (by decide),
      hv 41 (by decide),
      hv 42 (by decide),
      hv 43 (by decide)⟩
  · exact ⟨hv 44 (by decide),
      hv 45 (by decide),
      hv 46 (by decide),
      hv 47 (by decide),
      hv 48 (by decide),
      hv 49 (by decide),
      hv 50 (by decide),
      hv 51 (by decide)⟩
  · exact ⟨hv 52 (by decide),
      hv 53 (by decide),
      hv 54 (by decide),
      hv 55 (by decide)⟩
  · exact ⟨hv 56 (by decide),
      hv 57 (by decide),
      hv 58 (by decide),
      hv 59 (by decide),
      hv 60 (by decide),
      hv 61 (by decide),
      hv 62 (by decide),
      hv 63 (by decide)⟩
  · exact ⟨hv 64 (by decide),
      hv 65 (by decide),
      hv 66 (by decide),
      hv 67 (by decide)⟩

def plan (i j a b c o R Y Z : ℕ) : List (ℕ × ℕ) :=
  [(R,0),(Z,1),(i,0),(j,0),(a,0),(b,0),(c,0),(o,0),(Y,1)]

def compute : ℕ → List (ℕ × ℕ) → Code
  | _, [] => .skip
  | p, k :: ks => .seq (power k.1 k.2 p) (compute (p+1) ks)

def arg (d e : ℕ) (k : ℕ × ℕ) := if k.2 = 0 then d else e

def Good (w d e : ℕ) (k : ℕ × ℕ) :=
  (k.2 = 0 ∨ k.2 = 1) ∧ 0 < k.1 ∧ k.1 ≤ w ∧ k.1 ^ arg d e k ≤ w

def PowersAt (p d e : ℕ) (ks : List (ℕ × ℕ)) (m : Store) :=
  ∀ i (hi : i < ks.length), m (p+i) = (↑((ks[i]).1 ^ arg d e ks[i] : ℕ))

theorem powers_ready (h₀ : m 0 = (d : ℤ)) (h₁ : m 1 = (e : ℤ))
    (hv : PowersAt 10 d e (plan i j a b c o R Y Z) m) :
    Available m (powers i j a b c o R d Y Z e) := by
  intro k
  cases k with
  | mainDepth => exact h₀
  | tailDepth => exact h₁
  | rank => exact hv 0 (by simp [plan])
  | freq => exact hv 1 (by simp [plan])
  | dataA => exact hv 2 (by simp [plan])
  | dataB => exact hv 3 (by simp [plan])
  | midA => exact hv 4 (by simp [plan])
  | midB => exact hv 5 (by simp [plan])
  | midC => exact hv 6 (by simp [plan])
  | dataC => exact hv 7 (by simp [plan])
  | tail => exact hv 8 (by simp [plan])

theorem compute_run (hspace : 97 ≤ D.words) (h₀ : m 0 = (d : ℤ))
    (h₁ : m 1 = (e : ℤ)) (hd : d ≤ D.limit) (he : e ≤ D.limit)
    (ks : List (ℕ × ℕ)) (hs : ∀ k ∈ ks, Good D.limit d e k)
    (hp : 10 ≤ p) (ht : p+ks.length ≤ 20) :
    ∃ n t, Run D.input D.length D.words D.limit (compute p ks) m n t ∧
      t ≤ 1+ks.length*(91+39*(d+e)) ∧ PowersAt p d e ks n ∧
      (∀ k, k < 4 ∨ (8 ≤ k ∧ k < p) ∨ 20 ≤ k → n k = m k) := by
  induction ks generalizing p m with
  | nil => exact ⟨m,1,.skip,by simp,by simp [PowersAt],fun _ _ => rfl⟩
  | cons k ks ih =>
    rw [List.length_cons] at ht
    obtain ⟨hidx,hpos,hbase,hpow⟩ := hs k (by simp)
    have hi : m k.2 = (arg d e k : ℤ) := by rcases hidx with h|h <;> simp [arg,h,h₀,h₁]
    have hw : arg d e k ≤ D.limit := by unfold arg; split <;> assumption
    obtain ⟨x,hr,hvalue,_,hf⟩ := power_run (I := D.input) (l := D.length) (s := D.words)
      (dst := p) hpos (by omega) (by omega) (by omega) (by omega) (by omega) hi hw hbase hpow
    obtain ⟨n,t',hr',ht',hn,hg⟩ := ih (p := p+1)
      ((hf _ (by omega) (by omega)).trans h₀) ((hf _ (by omega) (by omega)).trans h₁)
      (fun l hl => hs l (List.mem_cons_of_mem _ hl)) (by omega) (by omega)
    refine ⟨n,_,.seq hr hr',?_,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul ks.length]
      have ha : arg d e k ≤ d+e := by unfold arg; split <;> omega
      omega
    · intro j hj
      cases j with
      | zero => exact (hg p (by omega)).trans hvalue
      | succ j =>
        rw [show p+j.succ = p+1+j by omega]
        exact hn j (Nat.lt_of_succ_lt_succ hj)
    · intro l hl
      exact (hg l (by omega)).trans (hf _ (by omega) (by omega))

end Word3.Stream.Meta
