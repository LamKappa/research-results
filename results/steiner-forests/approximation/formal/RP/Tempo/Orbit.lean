import RP.Tempo.Digits
namespace Tempo.Bin
open Cell Function
variable {I : Type} {x : I → Cell} {α β : Type} [Form α] [Form β]
    {l : I → List α} {b : I → β} {f : I → β → β}

omit [Form α] [Form β] in
theorem iterate_fold (f : β → β) (b : β) (l : List α) :
    l.foldr (fun _ => f) b = f^[l.length] b := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.foldr_cons,ih,List.length_cons,iterate_succ_apply']

theorem Easy.orbit (hl : Easy x l) (hb : Easy x b) {N : I → ℕ}
    (hn : Small (scale x) N)
    (hbound : ∀ i a, a ≤ (l i).length → length ((f i)^[a] (b i)) ≤ N i)
    (step : ∀ {J : Type} {j : J → I} {y : J → Cell}, Pass x y j →
      ∀ t,Easy y t → Easy y (fun i => f (j i) (t i))) :
    Easy x (fun i => (f i)^[(l i).length] (b i)) := by
  have h : Short x l b (fun i _ => f i) := by
    apply Short.of_bound hn
    intro i t ht
    rw [iterate_fold]
    exact hbound i _ ht.length_le
  exact (hl.iterate hb h (fun r _ t _ ht _ => step r t ht)).post
    fun _ => iterate_fold .. 

theorem encoder {a : List Bool} (n : ℕ) :
    a.foldr Nat.bit n=decode (a++n.bits) := by
  rw [decode,List.foldr_append]
  exact congrArg (a.foldr Nat.bit) (decode_bits n).symm

theorem Easy.packWith {s : I → List Bool} {v : I → ℕ}
    (h : Easy x s) (hv : Easy x v) :
    Easy x (fun i => (s i).foldr Nat.bit (v i)) :=
  (h.append hv.digits).decode.post fun _ => (encoder _).symm

theorem shrink_width (a : ℕ) : rank (a/2) + 1 ≤ rank a ∨ a=0 := by
  by_cases he : a=0
  · exact .inr he
  unfold rank
  rw [← Nat.div2_val,Nat.div2_bits_eq_tail,List.length_tail]
  have ha := (bits_empty a).not.mpr he
  have hh : a.bits.length ≠ 0 := mt List.length_eq_zero_iff.mp ha
  exact .inl (by omega)
end Tempo.Bin
