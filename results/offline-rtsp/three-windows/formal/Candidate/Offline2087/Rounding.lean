import Candidate.Offline2087.Stages

/-! §8.1. A whole edge is charged to the bin of its departure, even if it
crosses many time boundaries. Rounding and arrival clocks are separate. -/
namespace Offline2087
open OnlineRTSP
namespace Lattice

def round (h x : Rat) := (((x/h).ceil : Int) : Rat)*h
def stamp (h t : Rat) := min ((((t/h).floor+1 : Int) : Rat)*h) (1000000*h)

theorem round_bounds {h : Rat} (hp : 0 < h) (x : Rat) :
    x ≤ round h x ∧ round h x < x+h := by
  have a := Rat.mul_le_mul_of_nonneg_right (Rat.le_ceil (x:=x/h)) (Rat.le_of_lt hp)
  have b := Rat.mul_lt_mul_of_pos_right (Rat.ceil_lt (x:=x/h)) hp
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)] at a
  rw [Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt hp),Rat.one_mul] at b
  exact ⟨a,b⟩

theorem round_le {h x : Rat} (hp : 0 < h) (j : Int) :
    round h x ≤ (j:Rat)*h ↔ x ≤ (j:Rat)*h := by
  have e := Rat.div_mul_cancel (a:=x) (Rat.ne_of_gt hp)
  have l : (x/h).ceil ≤ j ↔ x/h ≤ (j:Rat) := Rat.ceil_le_iff
  rw [← Rat.intCast_le_intCast] at l
  unfold round
  constructor
  · exact fun a => Rat.le_trans (round_bounds hp x).1 a
  · intro xj
    exact Rat.mul_le_mul_of_nonneg_right
      (l.mpr (Rat.le_of_mul_le_mul_right (by rw [e];exact xj) hp)) (Rat.le_of_lt hp)

theorem round_tri {h x y z : Rat} (hp : 0 < h) (ht : z ≤ x+y) :
    round h z ≤ round h x + round h y := by
  have a := (round_bounds hp x).1
  have b := (round_bounds hp y).1
  have e : round h x + round h y = (((x/h).ceil + (y/h).ceil : Int):Rat)*h := by
    rw [Rat.intCast_add,Rat.add_mul];rfl
  rw [e]
  apply (round_le hp _).mpr
  rw [← e];grind

theorem round_zero (h : Rat) : round h 0 = 0 := by
  unfold round
  rw [Rat.div_def,Rat.zero_mul]
  have z : (0:Rat).ceil = (0:Int) := Rat.ceil_intCast 0
  rw [z,Rat.intCast_zero,Rat.zero_mul]

theorem round_pos {h x : Rat} (hp : 0 < h) (hx : 0 < x) : h ≤ round h x := by
  have le := (round_bounds hp x).1
  have f : (0:Rat) < ((x/h).ceil:Rat) := by
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hp)
    unfold round at le
    rw [Rat.zero_mul];grind
  have f' := Rat.intCast_pos.mp f
  have g : (1:Int) ≤ (x/h).ceil := by omega
  have j := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr g) (Rat.le_of_lt hp)
  rw [Rat.intCast_one,Rat.one_mul] at j
  exact j

variable {n : Nat}
def rounded (d : Data n) (h : Rat) (hp : 0 < h) : Data n where
  dist u v := round h (d.dist u v)
  work _ := 0
  diag u := by rw [d.diag,round_zero]
  symm u v := by rw [d.symm u v]
  tri u v w := round_tri hp (d.tri u v w)
  nonneg u v := Rat.le_trans (d.nonneg u v) (round_bounds hp _).1
  work_nonneg _ := Rat.le_refl

theorem rounded_strict (d : Data n) (h : Rat) (hp : 0 < h) (hd : Strict d) :
    Strict (rounded d h hp) := by
  intro a b e
  change round h (d.dist a b) = 0 at e
  have lo := (round_bounds hp (d.dist a b)).1
  have nn := d.nonneg a b
  exact hd _ _ (by grind)

theorem stamp_le {h : Rat} (hp : 0 < h) (t : Rat) : stamp h t ≤ t+h := by
  have a := Rat.mul_le_mul_of_nonneg_right (Rat.floor_le (t/h)) (Rat.le_of_lt hp)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)] at a
  unfold stamp
  rw [Rat.intCast_add,Rat.intCast_one]
  grind

theorem stamp_top {h : Rat} (hp : 0 < h) (t : Rat) (u : t ≤ 1000000*h) :
    t ≤ stamp h t ∧ stamp h t ≤ 1000000*h := by
  have b := Rat.mul_lt_mul_of_pos_right (Rat.lt_floor_add_one (t/h)) hp
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)] at b
  unfold stamp
  grind

theorem stamp_mono {h t u : Rat} (hp : 0 < h) (l : t ≤ u) :
    stamp h t ≤ stamp h u := by
  have e : t/h ≤ u/h := by
    apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp),Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    exact l
  have a := Rat.le_floor_iff.mpr (Rat.le_trans (Rat.floor_le _) e)
  have b := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (Int.add_le_add_right a 1))
    (Rat.le_of_lt hp)
  unfold stamp
  grind

theorem stamp_cell {h t : Rat} (hp : 0 < h) (ht : 0 ≤ t) :
    ∃ j : Nat, 1 ≤ j ∧ j ≤ 1000000 ∧ stamp h t = (j:Rat) * h := by
  have pos : 0 ≤ t/h := by
    apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.zero_mul,Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    exact ht
  have f : 0 ≤ (t/h).floor := Rat.le_floor_iff.mpr (by rw [Rat.intCast_zero]; exact pos)
  let k := (t/h).floor+1
  have kp : 0 < k := by unfold k;omega
  have kk : ((k.toNat:Nat):Rat) = (k:Rat) := by
    rw [← Rat.intCast_natCast,Int.toNat_of_nonneg (by omega)]
  by_cases sm : k ≤ 1000000
  · refine ⟨k.toNat,by omega,by omega,?_⟩
    have a := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr sm) (Rat.le_of_lt hp)
    rw [kk]
    change min ((k:Rat)*h) (1000000*h) = (k:Rat)*h
    rw [Rat.intCast_ofNat] at a
    grind
  · refine ⟨1000000,by decide,by decide,?_⟩
    have a := Rat.mul_le_mul_of_nonneg_right
      (Rat.intCast_le_intCast.mpr (show (1000000:Int) ≤ k by omega)) (Rat.le_of_lt hp)
    rw [Rat.intCast_ofNat] at a
    rw [Rat.natCast_ofNat]
    change min ((k:Rat)*h) (1000000*h) = 1000000*h
    grind

structure Hop (n : Nat) where
  src : Site n
  dst : Site n
  departure : Rat
  deriving DecidableEq

def journey (I : Input n) (x : Site n) (t : Rat) : List (Fin n) → List (Hop n)
  | [] => [⟨x,none,t⟩]
  | v :: xs =>
    ⟨x,some v,t⟩ :: journey I (some v) (max (t+I.d.dist x (some v)) (I.r v) + I.d.work v) xs

def price (d : Data n) (h : Rat) (e : Hop n) := round h (d.dist e.src e.dst)
def due (d : Data n) (h a T : Rat) (e : Hop n) :=
  if T ≤ stamp a e.departure then price d h e else 0

theorem journey_length (I : Input n) (x : Site n) (t : Rat) (l : List (Fin n)) :
    (journey I x t l).length = l.length+1 := by
  induction l generalizing x t with
  | nil => rfl
  | cons i l ih => simp only [journey,List.length_cons,ih]

theorem journey_range (I : Input n) (x : Site n) (t : Rat) (l : List (Fin n))
    (e : Hop n) (he : e ∈ journey I x t l) :
    t ≤ e.departure ∧ e.departure ≤ finish I.d I.r x t l := by
  induction l generalizing x t with
  | nil =>
    obtain rfl := List.mem_singleton.mp he
    have := I.d.nonneg x none
    simp only [finish];grind
  | cons i l ih =>
    have a := I.d.nonneg x (some i)
    have b := I.d.work_nonneg i
    rw [journey] at he
    rw [finish]
    rcases List.mem_cons.mp he with h|h
    · subst e
      have f := finish_future I.d I.r (some i)
        (max (t+I.d.dist x (some i)) (I.r i) + I.d.work i) l
      have p := I.d.nonneg (some i) none
      simp only;grind
    · have := ih _ _ h
      grind

theorem total_le (I : Input n) {h : Rat} (hp : 0 < h)
    (x : Site n) (t : Rat) (l : List (Fin n)) :
    t + sumOn (journey I x t l) (price I.d h) ≤
      finish I.d I.r x t l + ((l.length:Rat)+1)*h := by
  induction l generalizing x t with
  | nil =>
    change t + (round h (I.d.dist x none) + 0) ≤ t + I.d.dist x none + ((0:Rat)+1)*h
    have := (round_bounds hp (I.d.dist x none)).2
    grind
  | cons i l ih =>
    change t + (round h (I.d.dist x (some i)) +
      sumOn (journey I (some i) (max (t+I.d.dist x (some i)) (I.r i) + I.d.work i) l) _) ≤ _
    rw [finish,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
    have a := ih (some i) (max (t+I.d.dist x (some i)) (I.r i) + I.d.work i)
    have b := (round_bounds hp (I.d.dist x (some i))).2
    have c := I.d.work_nonneg i
    grind

theorem suffix_le (I : Input n) {h a : Rat} (hp : 0 < h) (ap : 0 < a)
    (x : Site n) (t T : Rat) (l : List (Fin n))
    (cut : ∃ e ∈ journey I x t l, T ≤ stamp a e.departure) :
    T + sumOn (journey I x t l) (due I.d h a T) ≤
      finish I.d I.r x t l + ((l.length:Rat)+1)*h + a := by
  induction l generalizing x t with
  | nil =>
    obtain ⟨e,m,k⟩ := cut
    obtain rfl := List.mem_singleton.mp m
    change T ≤ stamp a t at k
    have u := stamp_le ap t
    have v := (round_bounds hp (I.d.dist x none)).2
    change T + ((if T ≤ stamp a t then round h (I.d.dist x none) else 0) + 0) ≤
      t + I.d.dist x none + ((0:Rat)+1)*h + a
    rw [ite_eq_left k];grind
  | cons i l ih =>
    by_cases first : T ≤ stamp a t
    · have h₁ := total_le I hp x t (i::l)
      have h₂ := stamp_le ap t
      have sub : sumOn (journey I x t (i::l)) (due I.d h a T) ≤
          sumOn (journey I x t (i::l)) (price I.d h) := by
        apply sumOn_mono
        intro e _
        unfold due
        split
        · exact Rat.le_refl
        · exact Rat.le_trans (I.d.nonneg _ _) (round_bounds hp _).1
      grind
    · obtain ⟨e,m,k⟩ := cut
      rw [journey] at m
      rcases List.mem_cons.mp m with eq|m
      · subst e;exact False.elim (first k)
      · have z := ih _ _ ⟨e,m,k⟩
        rw [journey,finish,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
        change T + ((if T ≤ stamp a t then _ else 0) + _) ≤ _
        rw [ite_eq_right first,Rat.zero_add]
        apply Rat.le_trans z
        grind

end Lattice
end Offline2087
