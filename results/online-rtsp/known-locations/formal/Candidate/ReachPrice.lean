import Candidate.AggregateGrid
import Candidate.Numeric
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}

variable {a b : Record16}

theorem ceil_mono (a h : Int) (cap : a≤h*10000000000000000) :
    roundUpper a≤h := by
  have k := (integer_step a).2;omega

theorem ceil_at (ha : covered a=true) (hb : covered b=true)
    (cap : lineLeft a b≤lineRight a b n) : scalarUpper (up16 a b)≤priceAt n := by
  have u := projected ha hb
  rw [exact_all,show features.length=16 from rfl] at u
  unfold lineLeft lineRight at cap
  have k := to_price (b:=padding) (step:=step) cap u
  have z := Rat.intCast_le_intCast.mpr (ceil_mono _ ((n:Int)-padding) k)
  rw [Rat.intCast_sub,Rat.intCast_natCast,Rat.intCast_natCast] at z
  unfold priceAt scalarUpper;grind

theorem ceil_rect {f : A→Record16} {g : B→Record16} {cost : A→Nat}
    (pos : 0<l.length) (lc : ∀ a∈l,covered (f a)=true)
    (rc : ∀ b∈w,covered (g b)=true)
    (budget : ∀ a∈l,cost a≤2*padding) (ok : rectangle l f w g cost=true) :
    ∀ i∈l,∀ j∈w,scalarUpper (up16 (f i) (g j))≤priceAt (cost i) := by
  rw [rectangle,first_eq,second_eq _ _ _ _ _ pos,←table_length] at ok
  intro i mi j mj
  apply ceil_at (lc i mi) (rc j mj)
  refine checked_le ?_ ?_ ok (i,j) (occurs.mpr ⟨mi,mj⟩)
  · rintro ⟨x,y⟩ h
    have m := occurs.mp h
    exact small_left (lc x m.1) (rc y m.2)
  · rintro ⟨x,y⟩ h
    have m := occurs.mp h
    exact small_right (lc x m.1) (rc y m.2) (budget x m.1)

theorem swaps (a b : Record16) : up16 a b=up16 b a := by
  have eq (x y : Int) : conservative x y=conservative y x := by unfold conservative;grind
  have all (u v : Record16) (c : List Coord) : exactDot u v c=exactDot v u c := by
    induction c with
    | nil => rfl
    | cons i l ih =>
      change conservative _ _+exactDot u v l=conservative _ _+exactDot v u l
      rw [eq,ih]
  rw [←exact_all,←exact_all,all a b]

theorem ready_upper {f : A→Record16} {g : B→Record16} {a : A}
    (lc : ∀ a∈l,covered (f a)=true) (rc : ∀ b∈w,covered (g b)=true)
    (ok : paidDot l f w g u=true) (m : l[i]?=some a) :
    ∀ j∈w,scalarUpper (up16 (g j) (f a))≤priceAt (read u i) := by
  obtain ⟨q,test⟩ := Bool.and_eq_true_iff.mp ok
  have check : rectangle (prices l u) (fun p => f p.1) w g Prod.snd=true := by
    have fee := grid_map (prices l u) (fun i => norm (f i)) Prod.fst 1
    rw [trace_left] at fee
    unfold rectangle firstLine secondLine
    rw [trace_count,square_prices,←fee,(trace_grid q).1]
    exact test
  have k : 0<(prices l u).length := List.length_pos_of_mem (read_visible m u)
  intro j h
  rw [swaps]
  refine ceil_rect k ?_ rc (trace_grid q).2 check (a,read u i) (read_visible m u) j h
  intro x z;apply lc;rw [←trace_left l u]
  exact List.mem_map_of_mem z

end OnlineRTSP.Deterministic.Columns



