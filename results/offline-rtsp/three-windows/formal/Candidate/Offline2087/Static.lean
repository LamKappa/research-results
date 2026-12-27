import Candidate.Offline2087.Projection
import Candidate.StaticMachine

/-! §2.3 and §8.1. A genuine executable Christofides tour is costed on the
strict reduced midpoint metric. No approximation ratio is an input. -/
namespace Offline2087
open OnlineRTSP
variable {n : Nat}

def clients (l : List (Site n)) : List (Fin n) := l.flatMap Option.toList

theorem clients_map (l : List (Fin n)) : clients (l.map some) = l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [clients] at *; exact ih

theorem map_clients {l : List (Site n)} (h : none ∉ l) : (clients l).map some = l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases i with
    | none => exact False.elim (h (.head _))
    | some v =>
      have e : none ∉ l := fun m => h (.tail _ m)
      change (v :: clients l).map some = _
      rw [List.map_cons,ih e]

theorem erase_sites (n : Nat) :
    (sites n).erase none = (List.finRange n).map some := by simp [sites]

def tour (d : Data n) : List (Fin n) := clients (Bit.staticOrder d)
def routeLength (d : Data n) (x : Site n) (xs : List (Fin n)) :=
  Network.via (Network.geometry d) x none (xs.map some)
def tourLength (d : Data n) := routeLength d none (tour d)

theorem route_nil (d : Data n) (x : Site n) : routeLength d x [] = d.dist x none :=
  Network.via_nil ..
theorem route_step (d : Data n) (x : Site n) (i : Fin n) (l : List (Fin n)) :
    routeLength d x (i :: l) = d.dist x (some i) + routeLength d (some i) l := rfl

theorem tour_spec (d : Data n) :
    Full (tour d) ∧ ∀ l : List (Fin n), Full l →
      tourLength d ≤ 3/2 * routeLength d none l := by
  obtain ⟨_,_,H⟩ := Bit.static_machine
  obtain ⟨_,perm,_,le,_⟩ := H d
  rw [erase_sites] at perm
  have no : none ∉ Bit.staticOrder d := by
    intro h
    have := perm.mem_iff.mp h
    simp at this
  constructor
  · have a := List.Perm.flatMap_right Option.toList perm
    change (tour d).Perm (clients ((List.finRange n).map some)) at a
    rw [clients_map] at a
    exact a
  · intro l hl
    have hh : (none :: l.map some).Perm (sites n) := List.Perm.cons _ (hl.map some)
    have use := le _ hh
    unfold tourLength routeLength tour
    rw [map_clients no]
    exact use

theorem ignore_wait (d : Data n) (r : Calendar n) (x : Site n) (t : Rat)
    (l : List (Fin n)) : t + routeLength d x l ≤ finish d r x t l := by
  induction l generalizing x t with
  | nil => rw [route_nil,finish];exact Rat.le_refl
  | cons i l ih =>
    rw [route_step,finish]
    have a := d.work_nonneg i
    have b := ih (some i) (max (t+d.dist x (some i)) (r i)+d.work i)
    grind

theorem after_all (d : Data n) (r : Calendar n) (hz : ZeroWork d)
    (x : Site n) (t : Rat) (l : List (Fin n))
    (h : ∀ i ∈ l, r i ≤ t) : finish d r x t l = t + routeLength d x l := by
  induction l generalizing x t with
  | nil => rw [route_nil,finish]
  | cons i l ih =>
    have a := d.nonneg x (some i)
    have b := h i (.head _)
    have c : max (t+d.dist x (some i)) (r i) + d.work i = t+d.dist x (some i) := by
      rw [hz i]
      grind
    rw [finish,c,route_step,ih (some i) _ (fun j m =>
      Rat.le_trans (h j (.tail _ m)) (by grind))]
    grind

def lastDate (I : Input n) := latest I.r (List.finRange n)
def waitTourCost (I : Input n) := lastDate I + tourLength I.d
def upper (I : Input n) := max (waitTourCost (core I)) (depot I)
def fallback (I : Input n) := restore I (tour (core I).d)

theorem lastDate_spec (I : Input n) :
    (∀ i, I.r i ≤ lastDate I) ∧ 0 ≤ lastDate I ∧ lastDate I ≤ optimum I := by
  refine ⟨fun i => latest_ge _ (List.mem_finRange i),latest_nonneg ..,?_⟩
  apply (latest_le ..).mpr
  refine ⟨OPT_nonnegative ..,fun i _ => ?_⟩
  have a : I.r i + I.d.work i + I.d.dist (some i) none ≤ optimum I :=
    OPT_after I.d I.r i
  have b := I.d.work_nonneg i
  have c := I.d.nonneg (some i) none
  grind

theorem wait_tour (I : Input n) (hz : ZeroWork I.d) :
    finish I.d I.r none 0 (tour I.d) ≤ waitTourCost I ∧
    waitTourCost I ≤ 5/2 * optimum I := by
  obtain ⟨h,z,hh⟩ := lastDate_spec I
  have a := finish_monotone (d:=I.d) (r:=I.r) (r':=I.r) (fun _ => Rat.le_refl) none z (tour I.d)
  rw [after_all _ _ hz _ _ _ (fun i _ => h i)] at a
  have b := (tour_spec I.d).2 _ (optimum_full I.d I.r)
  have c := ignore_wait I.d I.r none 0 (optimumOrder I.d I.r)
  change 0+_ ≤ optimum I at c
  change _ ∧ lastDate I + tourLength I.d ≤ _
  exact ⟨a,by grind⟩

theorem fallback_spec (I : Input n) :
    Full (fallback I) ∧ finish I.d I.r none 0 (fallback I) ≤ upper I ∧
    optimum I ≤ upper I ∧ upper I ≤ 5/2 * optimum I := by
  have h := (tour_spec (core I).d).1
  have hf := restore_full I h
  have ub := restore_cost I h
  have lo : optimum I ≤ finish I.d I.r none 0 (restore I (tour (core I).d)) :=
    OPT_le_order I.d I.r hf
  have u := wait_tour (core I) (core_zero I)
  have eq := core_opt I
  have nn : 0 ≤ optimum I := OPT_nonnegative .. 
  unfold upper fallback
  exact ⟨hf,by grind,by grind,by grind⟩

end Offline2087
