import StaticCore.BitRat
namespace OnlineRTSP.Bit
open Stack

variable {A B I : Type}
theorem inc_len (k : Nat) : repeatN (fun v : Nat => v+1) 0 k=k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [repeatN,ih]

def strip (_l : List A) := fun z : List A × Nat =>
  if z.2=0 then z else (z.1.tail,z.2-1)

theorem strip_n (k a : Nat) (l : List A) :
    repeatN (strip l) (l,a) k=(l.drop (min k a),a-k) := by
  induction k with
  | zero => simp [repeatN]
  | succ k ih =>
    rw [repeatN,ih]
    unfold strip
    split
    · rename_i e
      rw [show min (k+1) a=min k a by omega,show a-(k+1)=a-k by omega]
    · rename_i e
      simp only [Nat.min_eq_left (by omega : k ≤ a),Nat.min_eq_left (by omega : k+1 ≤ a),
        List.tail_drop]
      rfl

variable [Codec A] [Codec B] {n : I → Nat} {s : I → Expr} {l : I → List A} {a : I → Nat}

theorem drop_width (l : List A) (k : Nat) : width (l.drop k) ≤ width l := by
  have e := width_append (l.take k) (l.drop k)
  rw [List.take_append_drop] at e
  have := width_length (l.take k);omega

theorem take_width (l : List A) (k : Nat) : width (l.take k) ≤ width l := by
  have e := width_append (l.take k) (l.drop k)
  rw [List.take_append_drop] at e
  have := width_length (l.drop k);omega

theorem Ready.length (h : Ready n s l) : Ready n s (fun i => (l i).length) := by
  have m := ((Bounded.const n 4).times h.lengthBound).plus (Bounded.const n 5)
  have al : ∀ i k, k ≤ (l i).length →
      width (Bit.repeatN (fun v : Nat => v+1) 0 k) ≤ 4*(l i).length+5 := by
    intro i k e
    rw [inc_len]
    have u := (width_nat k).2
    have := Nat.log2_le_self k;unfold OnlineRTSP.digits at u;omega
  exact (h.repeatN (h.const 0) (fun _ v => v+1) m al (fun _ _ t _ => t.add (t.const 1))).same
    (fun _ => inc_len _)

theorem Ready.drop (h : Ready n s l) (c : Ready n s a) :
    Ready n s (fun i => (l i).drop (a i)) := by
  have m := ((h.bound.plus ((Bounded.const n 4).times c.digits))).plus (Bounded.const n 2)
  have al : ∀ i k, k ≤ (l i).length →
      width (Bit.repeatN (strip (l i)) (l i,a i) k) ≤ width (l i)+4*OnlineRTSP.digits (a i)+2 := by
    intro i k _
    rw [strip_n,width_pair]
    have := drop_width (l i) (min k (a i))
    have := (width_nat (a i-k)).2
    have := digits_mono (Nat.sub_le (a i) k)
    omega
  have t := h.repeatN (h.pair c) (fun i => strip (l i)) m al (fun _ _ v _ =>
    (v.snd.zero.ite v (v.fst.tail.pair (v.snd.sub (v.const 1)))).same
      (fun j => by simp [strip]))
  exact t.fst.same (fun i => by
    rw [strip_n];dsimp only
    cases Nat.le_total (a i) (l i).length with
    | inl e => rw [Nat.min_eq_right e]
    | inr e => rw [Nat.min_eq_left e,List.drop_eq_nil_of_le e,List.drop_length])

theorem Ready.take (h : Ready n s l) (c : Ready n s a) :
    Ready n s (fun i => (l i).take (a i)) :=
  (h.rev.drop (h.length.sub c)).rev.same (fun i => by rw [←List.reverse_take,List.reverse_reverse])

theorem Ready.countAs (data : Ready n s l) :
    Ready n s (fun i => List.replicate (l i).length Unit.unit) :=
  (data.mapList (PolyTime.const Unit.unit)).same (fun _ => List.map_const')

theorem Ready.copies (data : Ready n s l) {t : I → B} (h : Ready n s t) :
    Ready n s (fun i => List.replicate (l i).length (t i)) :=
  (data.mapWith (fun i _ => t i) (fun _ hs => h.inMap hs)).same (fun _ => List.map_const')

end OnlineRTSP.Bit
