import Candidate.BitFlatten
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

theorem width_serial (q : Rat) : width q + 1 ≤ 12*(putRat q).length := by
  have := rwidth q
  have := width_bits q
  rw [size_putRat];omega

theorem Ready.tape {l : I → List Rat} {rest : I → Bits}
    (data : Ready n s (fun i => OnlineRTSP.tape (l i)++rest i))
    (num : Unary n s (fun i => (l i).length)) : Ready n s (fun i => (l i,rest i)) :=
  scan takeRat_put width_serial (PolyTime.id.asReady.takeRat) data num

def readMsg (l : Bits) :=
  if l.headD false then (some (takeRat l.tail).1,(takeRat l.tail).2) else (none,l.tail)

theorem read_message (x : Option Rat) (l : Bits) : readMsg (msgBits x++l)=(x,l) := by
  cases x with
  | none => rfl
  | some _ => simp [readMsg,msgBits,takeRat_put]

theorem message_width (x : Option Rat) : width x+1 ≤ 12*(msgBits x).length := by
  cases x with
  | none => decide
  | some v =>
    change weight (Expr.node (encode v) .tip)+1 ≤ 12*(true::putRat v).length
    rw [weight_node,weight_tip,List.length_cons]
    have a := width_serial v;unfold width at a
    omega

theorem read_time : PolyTime readMsg := by
  have h := (PolyTime.id (A:=Bits)).asReady
  have w := h.tail.takeRat
  exact (h.headD (h.const false)).ite (w.fst.some.pair w.snd)
    ((h.const (none:Option Rat)).pair h.tail)

theorem Ready.messages {l : I → List (Option Rat)}
    (data : Ready n s (fun i => (l i).flatMap msgBits))
    (num : Unary n s (fun i => (l i).length)) : Ready n s l := by
  have d := data.append (data.nil Bool)
  exact (scan read_message message_width read_time d num).fst

end OnlineRTSP.Bit
