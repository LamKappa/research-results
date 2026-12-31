import RP.Tempo.Powers
namespace Tempo.Bin
open Cell
variable {I : Type} {x : I → Cell} {a b : I → ℕ} {c : I → Bool} {l : I → List Bool}

theorem Easy.digits (h : Easy x a) : Easy x (fun i => (a i).bits) := h

theorem Easy.rank (h : Easy x a) : Small (scale x) (fun i => Tempo.Bin.rank (a i)) :=
  h.digits.len

theorem Easy.zero (h : Easy x a) : Knows x (fun i => a i=0) :=
  h.digits.empty.iff fun _ => bits_empty _

theorem Easy.half (h : Easy x a) : Easy x (fun i => a i / 2) := by
  have he : Easy x (fun i => (a i/2).bits) :=
    h.digits.drop.post fun i => (Nat.div2_bits_eq_tail (a i)).symm
  exact he

theorem Easy.lowBit (h : Easy x a) : Easy x (fun i => (a i).bodd) := by
  exact (h.digits.head (Easy.const x false)).post fun i => by
    rw [Nat.bodd_eq_bits_head]
    cases (a i).bits <;> rfl

theorem Easy.push (hc : Easy x c) (h : Easy x a) :
    Easy x (fun i => Nat.bit (c i) (a i)) := by
  have ht := (h.zero.and hc.bool.neg)
  have he : Easy x (fun i => (Nat.bit (c i) (a i)).bits) := by
    apply ht.cases
    · apply (Easy.const _ ([]:List Bool)).post
      intro i
      rw [i.property.1,Bool.eq_false_iff.mpr i.property.2]
      rfl
    · apply ((hc.cons h.digits).pull _).post
      exact fun i => (Nat.bits_append_bit _ _ fun h0 =>
        by_contra fun he => i.property ⟨h0,he⟩).symm
  exact he

theorem Easy.shl (ha : Easy x a) : Easy x (fun i => 2*a i) :=
  (Easy.const x false).push ha

theorem Easy.decode (hl : Easy x l) : Easy x (fun i => Tempo.Bin.decode (l i)) := by
  have hb : Short x l (fun _ => 0) (fun _ => Nat.bit) := by
    apply Short.of_bound ((Small.const _ 2).mul hl.len)
    intro i t hs
    exact (number_size (Tempo.Bin.decode t)).2.trans
      (Nat.mul_le_mul_left 2 ((fitDigits t).trans hs.length_le))
  exact hl.iterate (Easy.const _ 0) hb fun _ _ _ hc hn _ => hc.push hn

theorem Easy.switch {α : Type} [Form α] (hc : Easy x c) (f : Bool → α) :
    Easy x (fun i => f (c i)) :=
  (hc.bool.ite (const _ (f true)) (const _ (f false))).post fun i => by cases c i <;> rfl

theorem Easy.gate {α : Type} [Form α] {d : I → Bool} (hc : Easy x c) (hd : Easy x d)
    (f : Bool → Bool → α) : Easy x (fun i => f (c i) (d i)) :=
  (hc.bool.ite (hd.switch (f true)) (hd.switch (f false))).post fun i => by cases c i <;> rfl

theorem Easy.gate3 {α : Type} [Form α] {d e : I → Bool} (hc : Easy x c) (hd : Easy x d)
    (he : Easy x e) (f : Bool → Bool → Bool → α) :
    Easy x (fun i => f (c i) (d i) (e i)) :=
  (hc.bool.ite (hd.gate he (f true)) (hd.gate he (f false))).post fun i => by cases c i <;> rfl

end Tempo.Bin
