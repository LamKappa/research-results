import Word3.RankBounded

/-!
Short integer representation of one extension-field element. The constant
coefficient is the most significant base-p digit, matching allWords exactly.
This is not an encoding of the original source integers into larger machine words.
-/

namespace Word3.Rank.Packed
open Finset
variable {p a : ℕ} [hp : Fact p.Prime]

def digit (p a x i : ℕ) := if i < a then x / p^(a-1-i) % p else 0
def unpack (p a x : ℕ) : Dig p a := fun i => ↑(digit p a x i.val)
def packN (p a : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range a, f i * p^(a-1-i)
def pack (v : Dig p a) := ∑ i, (v i).val * p^(a-1-i.val)

theorem digit_lt (a x i : ℕ) : digit p a x i < p := by
  unfold digit
  split
  · exact Nat.mod_lt _ hp.out.pos
  · exact hp.out.pos

theorem digit_at (x : ℕ) (i : Fin a) : ((unpack p a x) i).val = digit p a x i.val :=
  (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (digit_lt _ _ _))

theorem digit_all (a x n : ℕ) : (atDegree (unpack p a x) n).val = digit p a x n := by
  by_cases h : n < a
  · rw [atDegree,dite_eq_left h]
    exact digit_at x ⟨n,h⟩
  · simp [atDegree,h,digit]

omit hp in
theorem pairs_range (m n : ℕ) :
    List.range (m*n) = (List.range m).flatMap (fun i =>
      (List.range n).map (fun j => i*n+j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,List.range_add,ih,List.range_succ,List.flatMap_append]
    simp

omit hp in
theorem fin_range_values (p : ℕ) : (List.finRange p).map Fin.val = List.range p := by
  apply List.ext_getElem
  · simp
  intro i hi hi'
  simp

theorem unpack_cons (i : Fin p) {j : ℕ} (hj : j < p^a) :
    unpack p (a+1) (i.val*p^a+j) =
      Fin.cons (i.val : ZMod p) (unpack p a j) := by
  funext t
  cases t using Fin.cases with
  | zero =>
    simp only [unpack,digit,Fin.val_zero, Nat.zero_lt_succ,↓reduceIte,Nat.add_sub_cancel,
      Nat.sub_zero,Fin.cons_zero]
    rw [Nat.mul_comm i.val, Nat.mul_add_div (Nat.pow_pos hp.out.pos),
      Nat.div_eq_of_lt hj,Nat.add_zero,Nat.mod_eq_of_lt i.isLt]
  | succ t =>
    have he : a+1-1-t.succ.val = a-1-t.val := by simp;omega
    simp only [unpack,Fin.cons_succ,digit,t.isLt,t.succ.isLt,↓reduceIte,he]
    let L := p^(a-1-t.val)
    have hdiv : L*p ∣ p^a := by
      rw [show L*p = p^(a-1-t.val+1) by rw [pow_succ]]
      exact Nat.pow_dvd_pow _ (by omega)
    change (((i.val*p^a+j)/L%p : ℕ) : ZMod p) = ↑(j/L%p)
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,
      ← Nat.mod_mod_of_dvd (i.val*p^a+j) hdiv,Nat.add_comm (i.val*p^a),
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj]

theorem allWords_numeric (a : ℕ) :
    allWords p a = (List.range (p^a)).map (unpack p a) := by
  induction a with
  | zero =>
    simp only [allWords,pow_zero]
    have he : (Fin.elim0 : Dig p 0) = unpack p 0 0 := funext fun i => i.elim0
    rw [he]
    rfl
  | succ a ih =>
    rw [allWords,pow_succ',pairs_range,← fin_range_values p,List.flatMap_map,List.map_flatMap]
    apply List.flatMap_congr
    intro i _
    rw [ih,List.map_map,List.map_map]
    apply List.map_congr_left
    intro j hj
    exact (unpack_cons i (List.mem_range.mp hj)).symm

theorem unpack_surj (v : Dig p a) : ∃ x < p^a, unpack p a x = v := by
  have hm := mem_allWords v
  rw [allWords_numeric,List.mem_map] at hm
  obtain ⟨x,hx,he⟩ := hm
  exact ⟨x,List.mem_range.mp hx,he⟩

omit hp in
theorem packN_eq {v : Dig p a} {f : ℕ → ℕ} (he : ∀ i : Fin a, f i.val = (v i).val) :
    packN p a f = pack v := by
  rw [packN,Finset.sum_range,pack]
  exact sum_congr rfl fun i _ => by rw [he]

theorem pack_cons (i : Fin p) (v : Dig p a) :
    pack (Fin.cons (i.val : ZMod p) v : Dig p (a+1)) = i.val * p^a + pack v := by
  rw [pack, Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.val_zero,Nat.add_sub_cancel,Nat.sub_zero,
    ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt,Fin.cons_succ]
  apply congrArg (i.val * p^a + ·)
  exact sum_congr rfl fun j _ => by rw [show a-j.succ.val = a-1-j.val by simp;omega]

theorem pack_unpack {x : ℕ} (hx : x < p^a) : pack (unpack p a x) = x := by
  induction a generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    simp [pack,show x=0 by omega]
  | succ a ih =>
    have ht : 0 < p^a := Nat.pow_pos hp.out.pos
    rw [pow_succ'] at hx
    have hi : x/p^a < p := (Nat.div_lt_iff_lt_mul ht).mpr hx
    let i : Fin p := ⟨x/p^a,hi⟩
    have hj := Nat.mod_lt x ht
    have hsplit : i.val*p^a + x%p^a = x := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod x (p^a)
    calc
      _ = pack (unpack p (a+1) (i.val*p^a+x%p^a)) := by rw [hsplit]
      _ = x := by rw [unpack_cons i hj,pack_cons,ih hj,hsplit]

theorem unpack_pack (v : Dig p a) : unpack p a (pack v) = v := by
  obtain ⟨x,hx,rfl⟩ := unpack_surj v
  rw [pack_unpack hx]

theorem pack_lt (v : Dig p a) : pack v < p^a := by
  obtain ⟨x,hx,rfl⟩ := unpack_surj v
  rw [pack_unpack hx]
  exact hx

end Word3.Rank.Packed
