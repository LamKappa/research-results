import Candidate.VirtualPrice
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}


def nextPoint (o : V) (p : List (V × Rat)) := (p.headD (o,0)).1

def timedBill (d : Space V) (se : List (Ball V)) (t : Stage V)
    (o : V) (time : Rat) (a : Ball V) : List (V × Rat) → Rat
  | [] => 0
  | (x,stamp)::p =>
    (if time < stamp then internalBill d se t (x,nextPoint o p) a else 0)+timedBill d se t o time a p

theorem already_late (d : Space V) (se : List (Ball V)) (t : Stage V)
    (o : V) (a : Ball V) (early : ∀ z ∈ v::p, time < z.2) :
    timedBill d se t o time a (v::p)=areaI d se t (moves v.1 (roadList o p)) a := by
  induction p generalizing v with
  | nil =>
    rcases v with ⟨x,w⟩
    rw [timedBill,ite_eq_left (show time<w from early _ (.head _))];rfl
  | cons b p ih =>
    rcases v with ⟨x,w⟩
    rw [timedBill,ite_eq_left (show time<w from early _ (.head _)),
      ih (fun z m => early _ (.tail _ m))];rfl

theorem by_time (d : Space V) (se : List (Ball V)) (t : Stage V) (o : V) (a : Ball V)
    (time : Rat) (mono : p.Pairwise (fun u v => u.2 ≤ v.2)) :
    timedBill d se t o time a p=younger d se t o p time a := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    obtain ⟨e,s⟩ := List.pairwise_cons.mp mono
    obtain ⟨x,u⟩ := v
    by_cases k : u ≤ time
    · rw [timedBill,ite_eq_right (show ¬ time<u by grind),Rat.zero_add]
      have eq : suffixAt ((x,u)::p) time=suffixAt p time := by simp [suffixAt,List.dropWhile,k]
      rw [younger,lateEdges,eq];exact ih s
    · have eq : suffixAt ((x,u)::p) time=(x,u)::p := by simp [suffixAt,List.dropWhile,k]
      rw [younger,lateEdges,eq]
      apply already_late (v:=(x,u))
      intro z m;rcases List.mem_cons.mp m with eq|n
      · rw [eq];exact (by grind : time < u)
      · have := e _ n;grind

omit [DecidableEq V] in
theorem chrono (u : V × Rat) (e : Follows d r (u::(p++[(o,C)]))) :
    p.Pairwise (fun v w => v.2 ≤ w.2) := by
  induction p generalizing u with
  | nil => exact .nil
  | cons v p ih =>
    have q := e.2.2
    exact .cons (fun z m => (next_later (x:=v.1) (t:=v.2) q z (List.mem_append_left _ m)).1) (ih v q)

theorem drop_zero (time : Rat) (a : Ball V) (o : V)
    (clear : ∀ z ∈ prior, house d se t z.1=some a → z.2 ≤ time) :
    timedBill d se t o time a (prior++tail)=timedBill d se t o time a tail := by
  induction prior with
  | nil => rfl
  | cons v p ih =>
    rcases v with ⟨x,u⟩
    have bound : house d se t x=some a → u≤time := clear _ (.head _)
    rw [List.cons_append,timedBill,ih (fun _ m => clear _ (.tail _ m))]
    split
    · rw [internalBill,billAt,ite_eq_right (show house d se t x≠some a by grind),Rat.zero_add]
    · rw [Rat.zero_add]

theorem timed_le (d : Space V) (se : List (Ball V)) (t : Stage V)
    (o : V) (a : Ball V) (time : Rat) (v : V × Rat) (p : List (V × Rat)) :
    timedBill d se t o time a (v::p) ≤ areaI d se t (moves v.1 (roadList o p)) a := by
  have q (x : V × Rat) (l : List (V × Rat)) :
      timedBill d se t o time a (x::l) ≤
        internalBill d se t (x.1,nextPoint o l) a+timedBill d se t o time a l := by
    rcases x with ⟨u,r⟩;rw [timedBill]
    apply Rat.add_le_add_right.mpr
    split
    · exact Rat.le_refl
    · exact internal_positive ..
  induction p generalizing v with
  | nil => exact q _ _
  | cons x p ih => exact Rat.le_trans (q v _) (Rat.add_le_add_left.mpr (ih _))

end OnlineRTSP.Geo
