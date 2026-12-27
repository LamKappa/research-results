import Candidate.Offline2087.ThreeWindows
import Candidate.Offline2087.Clocks

/-! The header and every signed numerator and positive denominator are paid
for. The comparison clock may be specified only by its rational lower bounds. -/
namespace Offline2087
open OnlineRTSP

variable {n : Nat}
def digitCount (d : Data n) (r : Calendar n) :=
  digits n + totalBits ratBits (allFields d r)

theorem input_length (d : Data n) (r : Calendar n) :
    digitCount d r ≤ inputBits d r ∧ inputBits d r ≤ 3*digitCount d r+1 := by
  have u (l : List Rat) : l.length≤totalBits ratBits l := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons x l ih =>
      have := Nat.lt_of_lt_of_le (width_pos x) (width_bits x).1
      rw [List.length_cons,totalBits];omega
  have k := u (allFields d r)
  rw [fields_length] at k
  rw [input_count,digitCount];omega

theorem receipt_size (d : Data n) (r : Calendar n) (x : Site n) (t : Rat) (w : List (Fin n)) :
    (schedule d r x t w).length=w.length+1 := by
  induction w generalizing x t with
  | nil => rfl
  | cons i u ih =>
    simp only [schedule,List.length_cons,ih]

theorem service_stamps (d : Data n) (r : Calendar n) (x : Site n) (t : Rat)
    (w : List (Fin n)) :
    (schedule d r x t w).map Prod.snd = w.map (fun i => i.val+1) ++ [0] ∧
      (schedule d r x t w).getLast?=some (finish d r x t w,0) ∧
      ∀ j : Fin n, ∀ b, (b,j.val+1) ∈ schedule d r x t w → r j≤b := by
  induction w generalizing x t with
  | nil =>
    simp [schedule,finish]
  | cons i w ih =>
    let a := max (t+d.dist x (some i)) (r i)
    obtain ⟨p,q,u⟩ := ih (some i) (a+d.work i)
    let part := schedule d r (some i) (a+d.work i) w
    change ((a,i.val+1)::part).map _=_ ∧ ((a,i.val+1)::part).getLast?=_ ∧ _
    have ne : part≠[] := by
      have b : part.length=w.length+1 := receipt_size ..
      intro e;rw [e,List.length_nil] at b;omega
    refine ⟨?_,?_,?_⟩
    · rw [List.map_cons,List.map_cons,List.cons_append,show part.map Prod.snd=_ from p]
    · rw [List.getLast?_cons_of_ne_nil ne];exact q
    · intro j b m
      change (b,j.val+1) ∈ (a,i.val+1)::part at m
      rcases List.mem_cons.mp m with e|v
      · have h := Prod.mk.inj e
        have eq : j=i := Fin.ext (Nat.add_right_cancel h.2)
        rw [eq,h.1];unfold a;grind
      · exact u _ _ v

theorem continuous (i : Case) (e : Clock.Instant)
    (h : Clock.Admissible i.inp.d i.inp.r e) :
    e ((result threeWindows i).endTime/factor) := by
  obtain ⟨_,_,q⟩ := threeWindows_spec
  obtain ⟨_,_,_,_,_,b,_⟩ := q i
  have k := (Clock.minimum _ _).2 e h
  have f : 0<factor := by decide +kernel
  apply h.1 _ _ _ k
  apply Rat.le_of_mul_le_mul_right _ f
  rw [Rat.div_mul_cancel (Rat.ne_of_gt f),Rat.mul_comm _ factor]
  exact b

theorem exact_output :
    ∃ (machine : Machine) (q : Poly), ∀ i : Case, ∃ k,
      machine.Sends i.payload k (tapeOut threeWindows i) ∧
      (∀ n out, machine.Sends i.payload n out → k=n ∧ out=tapeOut threeWindows i) ∧
      (tapeOut threeWindows i).length≤k ∧ k≤q.atN (digitCount i.inp.d i.inp.r) ∧
      (readTape (tapeOut threeWindows i)).length=i.n+1 ∧
      (readTape (tapeOut threeWindows i)).map Prod.snd =
        (threeWindows i).map (fun j => j.val+1) ++ [0] ∧
      (readTape (tapeOut threeWindows i)).getLast?=some ((result threeWindows i).endTime,0) ∧
      Valid i.inp (result threeWindows i) ∧
      (result threeWindows i).endTime≤factor*optimum i.inp ∧
      factor*optimum i.inp≤(2087/1000:Rat)*optimum i.inp := by
  obtain ⟨m,p,u⟩ := threeWindows_spec
  refine ⟨m,p.substP (3*Poly.var+1),?_⟩
  intro i
  obtain ⟨k,d,b,_,v,r,_⟩ := u i
  refine ⟨k,d,fun _ _ a => ⟨(d.unique a).1,(d.unique a).2.symm⟩,d.writes,?_,?_,?_,?_,v,r,?_⟩
  · rw [Poly.subst_eval]
    exact Nat.le_trans b (p.mono (input_length ..).2)
  · have c : Full (threeWindows i) := by
      change Full (result threeWindows i).order;rw [←v.2.1];exact v.1.2.2
    rw [tapeOut,decode_rows,tickets,receipt_size,c.length_eq,List.length_finRange]
  · rw [tapeOut,decode_rows];exact (service_stamps ..).1
  · rw [tapeOut,decode_rows]
    exact (service_stamps i.inp.d i.inp.r none 0 (threeWindows i)).2.1
  · exact Rat.mul_le_mul_of_nonneg_right (by decide +kernel)
      (show 0≤optimum i.inp from OPT_nonnegative ..)
end Offline2087
