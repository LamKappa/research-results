import Merge

/-!
A block outside the original data may have an arbitrary local maximizer.
On a real output diagonal every valid sum is above 6T, and every padded
sum is below 5T. Only the maximizer over *all* blocks is decoded.
-/
namespace MinPlus.Signed

def width : List Int → Nat
  | [] => 1
  | z :: zs => max (z.natAbs.log2 + 1) (width zs)

def m (A B : List Int) := max (width A) (width B)
def T (A B : List Int) : Nat := 2 ^ m A B

def word (s : Nat) (l : List Int) (i : Nat) : Nat :=
  if h : i < l.length then (4*(s : Int) - l[i]).toNat else 0

def X (A B : List Int) (a : Nat) := word (T A B) A a
def Y (A B : List Int) (N q : Nat) :=
  if q < N then 0 else word (T A B) B (q-N)

def score (A B : List Int) (N k a : Nat) :=
  X A B a + Y A B N (k+N-a)

def slots (A B : List Int) :=
  if A.length = 0 ∨ B.length = 0 then 0 else A.length + B.length - 1

structure Out where
  value : Int
  left : Nat
  right : Nat
  ties : Nat
  deriving Repr, DecidableEq

def decode (A B : List Int) (k a s : Nat) (n : Int) : Out :=
  ⟨8*(T A B : Int) - s, a, k-a, n.toNat⟩

def total (A B : List Int) (i j : Nat) := A.getD i 0 + B.getD j 0

def Legal (A B : List Int) (k i : Nat) : Prop :=
  i < A.length ∧ i ≤ k ∧ k-i < B.length

instance legalDecidable (A B : List Int) (k i : Nat) : Decidable (Legal A B k i) := by
  unfold Legal
  infer_instance

def optimalIndices (A B : List Int) (k : Nat) (v : Int) : List Nat :=
  (List.range A.length).filter (fun i => decide (Legal A B k i ∧ total A B i (k-i) = v))

def Spec (A B : List Int) (k : Nat) (o : Out) : Prop :=
  o.left < A.length ∧ o.right < B.length ∧ o.left + o.right = k ∧
  o.value = total A B o.left o.right ∧
  (∀ i j, i < A.length → j < B.length → i+j = k → o.value ≤ total A B i j) ∧
  o.ties = (optimalIndices A B k o.value).length

def Solved (A B : List Int) (ans : List Out) : Prop :=
  ans.length = slots A B ∧ ∀ k, ∀ h : k < ans.length, Spec A B k ans[k]

variable {A B : List Int} {N k i a : Nat} {n : Int}

theorem width_pos (l : List Int) : 0 < width l := by
  cases l <;> simp [width] <;> omega

theorem m_pos (A B : List Int) : 0 < m A B :=
  Nat.lt_of_lt_of_le (width_pos A) (Nat.le_max_left _ _)

theorem width_le {l : List Int} {u : Nat} (hu : 0 < u)
    (h : ∀ z ∈ l, z.natAbs.log2 + 1 ≤ u) : width l ≤ u := by
  induction l with
  | nil => exact hu
  | cons z l ih =>
    have hz := h z (by simp)
    have hl := ih (fun x hx => h x (by simp [hx]))
    rw [width]
    omega

theorem mag_lt {l : List Int} {u : Nat} (hu : width l ≤ u)
    {z : Int} (hz : z ∈ l) : z.natAbs < 2^u := by
  apply Nat.lt_of_lt_of_le Nat.lt_log2_self
  apply Nat.pow_le_pow_right (by decide)
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rw [width] at hu
    rcases List.mem_cons.mp hz with rfl | h
    · omega
    · exact ih (by omega) h

theorem word_exact {l : List Int} (hw : width l ≤ m A B)
    (hi : i < l.length) :
    (word (T A B) l i : Int) = 4*(T A B : Int) - l.getD i 0 ∧
    3*T A B < word (T A B) l i ∧ word (T A B) l i < 5*T A B := by
  have hz : l[i].natAbs < T A B := mag_lt hw (List.getElem_mem hi)
  simp only [word, dite_eq_left hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]
  omega

theorem word_lt {l : List Int} (hw : width l ≤ m A B) (i : Nat) :
    word (T A B) l i < 5*T A B := by
  by_cases hi : i < l.length
  · exact (word_exact hw hi).2.2
  · have ht : 0 < T A B := Nat.two_pow_pos _
    simp only [word, dite_eq_right hi]
    omega

theorem X_lt (A B : List Int) (i : Nat) : X A B i < 5*T A B :=
  word_lt (Nat.le_max_left _ _) i

theorem Y_lt (A B : List Int) (N q : Nat) : Y A B N q < 5*T A B := by
  unfold Y
  split
  · have ht : 0 < T A B := Nat.two_pow_pos _
    omega
  · exact word_lt (Nat.le_max_right _ _) _

theorem X_bits (A B : List Int) (i : Nat) : X A B i < 2^(m A B+3) := by
  rw [Nat.pow_add]
  have := X_lt A B i
  unfold T at this
  omega

theorem Y_bits (A B : List Int) (N q : Nat) : Y A B N q < 2^(m A B+3) := by
  rw [Nat.pow_add]
  have := Y_lt A B N q
  unfold T at this
  omega

theorem slots_nil_left (B : List Int) : slots [] B = 0 := by simp [slots]
theorem slots_nil_right (A : List Int) : slots A [] = 0 := by simp [slots]

theorem slots_pos_iff :
    k < slots A B ↔ ∃ i j, i < A.length ∧ j < B.length ∧ i+j = k := by
  unfold slots
  split
  · constructor
    · intro
      omega
    · rintro ⟨i,j,hi,hj,_⟩
      omega
  · constructor
    · intro hk
      exact ⟨min k (A.length-1), k-min k (A.length-1), by omega, by omega, by omega⟩
    · rintro ⟨i,j,hi,hj,he⟩
      omega

theorem valid_score (N : Nat) (hi : Legal A B k i) :
    (score A B N k i : Int) = 8*(T A B : Int) - total A B i (k-i) ∧
    6*T A B < score A B N k i := by
  obtain ⟨hia,hik,hib⟩ := hi
  have hX := word_exact (A:=A) (B:=B) (Nat.le_max_left _ _) hia
  have hY := word_exact (A:=A) (B:=B) (Nat.le_max_right _ _) hib
  unfold score X Y total
  rw [ite_eq_right (show ¬ k+N-i < N by omega), show k+N-i-N = k-i by omega]
  omega

theorem invalid_score (hN : 0 < N) (hi : ¬ Legal A B k i) :
    score A B N k i < 5*T A B := by
  by_cases ha : i < A.length
  · have hx := X_lt A B i
    unfold score Y
    split
    · omega
    · unfold Legal at hi
      rw [word, dite_eq_right (show ¬ k+N-i-N < B.length by omega)]
      omega
  · unfold score X
    rw [word, dite_eq_right ha, Nat.zero_add]
    exact Y_lt _ _ _ _

theorem best_legal (hN : A.length+B.length ≤ N) (hk : k < slots A B)
    (hmax : ∀ i, i < N → score A B N k i ≤ score A B N k a) : Legal A B k a := by
  obtain ⟨i,j,hi,hj,he⟩ := slots_pos_iff.mp hk
  have hi' : Legal A B k i := ⟨hi,by omega,by omega⟩
  have he' := (valid_score N hi').2
  have hm := hmax i (by omega)
  by_cases ha : Legal A B k a
  · exact ha
  · have := invalid_score (N:=N) (by omega) ha
    omega

theorem optimal_iff (hN : 0 < N) (ha : Legal A B k a) (i : Nat) :
    score A B N k i = score A B N k a ↔
      Legal A B k i ∧ total A B i (k-i) = total A B a (k-a) := by
  have hsa := valid_score N ha
  by_cases hi : Legal A B k i
  · have hsi := valid_score N hi
    rw [and_iff_right hi]
    omega
  · have hsi := invalid_score hN hi
    simp only [hi, false_and, iff_false]
    omega

theorem sum_eq_length (hN : A.length ≤ N) (ha : Legal A B k a) :
    ((List.range N).map (fun i =>
       if score A B N k i = score A B N k a then (1:Int) else 0)).sum =
      ((optimalIndices A B k (total A B a (k-a))).length : Int) := by
  have hpos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le a) (Nat.lt_of_lt_of_le ha.1 hN)
  have he : ((List.range N).map fun i =>
      if score A B N k i = score A B N k a then (1:Int) else 0) =
      ((List.range N).map fun i =>
      if Legal A B k i ∧ total A B i (k-i) = total A B a (k-a) then (1:Int) else 0) := by
    apply List.map_congr_left
    intro i _
    simp only [optimal_iff hpos ha i]
  rw [he, Diag.indicator_length]
  let P := fun i => decide (Legal A B k i ∧ total A B i (k-i) = total A B a (k-a))
  have hl : (List.range N).filter P = (List.range A.length).filter P := by
    have hu : (List.range N) = List.range A.length ++
        (List.range (N-A.length)).map (fun x => A.length + x) := by
      simpa only [Nat.add_sub_of_le hN] using
        (List.range_add (n:=A.length) (m:=N-A.length))
    rw [hu, List.filter_append]
    have hh : ((List.range (N-A.length)).map (fun x => A.length + x)).filter P = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i hi
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
      intro hh
      have hw : Legal A B k (A.length + x) := (of_decide_eq_true hh).1
      exact Nat.not_lt_of_ge (Nat.le_add_right _ _) hw.1
    rw [hh,List.append_nil]
  exact congrArg (fun l : List Nat => (l.length : Int)) hl

theorem decode_ok (hN : A.length+B.length ≤ N) (hk : k < slots A B)
    (_ha : a < N) (hmax : ∀ i, i < N → score A B N k i ≤ score A B N k a)
    (hc : n = ((List.range N).map fun i =>
      if score A B N k i = score A B N k a then (1:Int) else 0).sum) :
    Spec A B k (decode A B k a (score A B N k a) n) := by
  have hga := best_legal hN hk hmax
  have hs := (valid_score N hga).1
  have hi := sum_eq_length (N:=N) (by omega) hga
  obtain ⟨ha₁,ha₂,ha₃⟩ := hga
  unfold Spec decode
  dsimp only
  rw [show 8*(T A B : Int) - (score A B N k a : Int) = total A B a (k-a) by omega]
  refine ⟨ha₁, ha₃, by omega, rfl, ?_, by rw [hc, hi, Int.toNat_natCast]⟩
  intro i j hi' hj he
  have hgi : Legal A B k i := ⟨hi',by omega,by omega⟩
  have hsi := (valid_score N hgi).1
  have hm := hmax i (by omega)
  rw [show k-i = j by omega] at hsi
  omega

theorem spec_ties {o : Out} (ho : Spec A B k o) : o.ties ≤ A.length := by
  rw [ho.2.2.2.2.2]
  unfold optimalIndices
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

end MinPlus.Signed
