import StaticCore.BitFlatten
namespace OnlineRTSP.Bit
open Stack

variable {A I : Type}

def oneMore (read : Bits → A × Bits) (u : List A × Bits) :=
  let x := read u.2
  (x.1 :: u.1,x.2)

theorem scan_eq (write : A → Bits) (read : Bits → A × Bits)
    (law : ∀ x rest, read (write x ++ rest) = (x,rest)) (l : List A) (t : Bits) (u : List A) :
    repeatN (oneMore read) (u,l.flatMap write++t) l.length=(l.reverse++u,t) := by
  induction l generalizing u with
  | nil => rfl
  | cons v l ih =>
    rw [List.flatMap_cons,List.append_assoc,List.length_cons,repeat_succ]
    simp only [oneMore,law]
    rw [ih,List.reverse_cons,List.append_assoc];rfl

variable [Codec A]
theorem width_scan (write : A → Bits)
    (size : ∀ x, width x+1 ≤ 12*(write x).length) (l : List A) :
    width l ≤ 12*(l.flatMap write).length + 1 := by
  induction l with
  | nil => rw [width_nil,List.flatMap_nil,List.length_nil];decide
  | cons x l ih =>
    rw [width_cons,List.flatMap_cons,List.length_append]
    have := size x;omega

theorem scan_bound (write : A → Bits) (read : Bits → A × Bits)
    (law : ∀ x rest, read (write x ++ rest) = (x,rest))
    (size : ∀ x, width x+1 ≤ 12*(write x).length)
    (l : List A) (t : Bits) {k : Nat} (bound : k ≤ l.length) :
    width (repeatN (oneMore read) ([],l.flatMap write++t) k) ≤ 12*(l.flatMap write++t).length+3 := by
  have h := scan_eq write read law (l.take k) ((l.drop k).flatMap write++t) []
  rw [←List.append_assoc,←List.flatMap_append,List.take_append_drop,List.length_take,Nat.min_eq_left bound,
    List.append_nil] at h
  rw [h,width_pair,width_reverse]
  have a := width_scan write size (l.take k)
  have b := (width_bits_nat ((l.drop k).flatMap write++t)).2
  have e := congrArg (fun v => (List.flatMap write v).length) (List.take_append_drop k l)
  simp only [List.flatMap_append,List.length_append] at e b ⊢
  omega

variable {n : I → Nat} {s : I → Expr}
theorem Ready.scan {write : A → Bits} {read : Bits → A × Bits}
    (law : ∀ x rest, read (write x ++ rest) = (x,rest))
    (size : ∀ x, width x+1 ≤ 12*(write x).length)
    (p : PolyTime read) {l : I → List A} {rest : I → Bits}
    (data : Ready n s (fun i => (l i).flatMap write++rest i))
    (num : Unary n s (fun i => (l i).length)) :
    Ready n s (fun i => (l i,rest i)) := by
  have cap := ((Bounded.const n 12).times data.lengthBound).plus (Bounded.const n 3)
  have out := num.asList.repeatN ((data.nil A).pair data) (fun _ => oneMore read) cap
    (fun i k h => scan_bound write read law size (l i) (rest i) (by rwa [List.length_replicate] at h))
    (fun _ _ t _ => (((t.snd.map p).fst).cons t.fst).pair (t.snd.map p).snd)
  exact (out.fst.rev.pair out.snd).same (fun i => by
    simp only [List.length_replicate,scan_eq write read law,List.append_nil,List.reverse_reverse])

end OnlineRTSP.Bit
