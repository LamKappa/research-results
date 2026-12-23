import Candidate.BitLegs
namespace OnlineRTSP.Bit
open Stack
variable {k : Nat}

structure Car (k : Nat) where
  place : Site k
  time : Rat
  owed : Owed k
  log : Log k

def garage (k : Nat) : Car k := ⟨none,0,List.finRange k,[]⟩

def drive (d : Data k) (r : Calendar k) (p : Car k) (e : Record (Site k)) : Car k :=
  let i := admit r p.owed p.place e.atTime
  ⟨e.item,depart d r p.place p.time e.atTime i + d.dist p.place e.item,
    debit p.owed i,p.log ++ visit d r p.place p.time e.atTime i e.item⟩

def state (d : Data k) (r : Calendar k) (l : Flights k) :=
  l.foldl (drive d r) (garage k)

def poseBits (p : Car k) :=
  (tagSite p.place,p.time,p.owed.map Fin.val,entries p.log)

theorem drive_log (d : Data k) (r : Calendar k) (p : Car k) (l : Flights k) :
    (l.foldl (drive d r) p).log=p.log++transfer d r p.place p.time p.owed l := by
  induction l generalizing p with
  | nil => simp [transfer]
  | cons e l ih =>
    rcases e with ⟨b,y⟩
    rw [List.foldl_cons,ih,transfer]
    simp only [drive,List.append_assoc]

theorem drive_owed (d : Data k) (r : Calendar k) (p : Car k) (l : Flights k) :
    (l.foldl (drive d r) p).owed.Sublist p.owed := by
  induction l generalizing p with
  | nil => exact List.Sublist.refl _
  | cons e l ih =>
    rw [List.foldl_cons]
    apply (ih _).trans
    simp only [drive]
    cases admit r p.owed p.place e.atTime with
    | none => exact List.Sublist.refl _
    | some i => exact List.erase_sublist

theorem state_owed (d : Data k) (r : Calendar k) (l : Flights k) :
    (state d r l).owed.Nodup := (List.nodup_finRange k).sublist (drive_owed d r (garage k) l)

theorem drive_clock {d : Data k} {r : Calendar k} (p : Car k) (l : Flights k)
    {a b : Nat} (h : Controlled d r a) (init : OnlineRTSP.width p.time ≤ b)
    (data : ∀ e ∈ l, OnlineRTSP.width e.atTime ≤ b) :
    OnlineRTSP.width (l.foldl (drive d r) p).time ≤ flightBound a b l.length := by
  induction l generalizing p b with
  | nil => simp only [List.foldl_nil,flightBound,List.length_nil];omega
  | cons e l ih =>
    have z := data e (.head _)
    have t := departure_width h p.place (admit r p.owed p.place e.atTime) p.time e.atTime
    have u := width_add (depart d r p.place p.time e.atTime (admit r p.owed p.place e.atTime))
      (d.dist p.place e.item)
    have := h.arc p.place e.item
    have lo : OnlineRTSP.width (drive d r p e).time ≤ max b a+(2*a+4) := by
      simp only [drive];omega
    have y := ih _ lo (fun s h => by have := data s (.tail _ h);omega)
    rw [List.foldl_cons,List.length_cons]
    unfold flightBound at y ⊢;rw [Nat.succ_mul];omega

theorem transfer_len (d : Data k) (r : Calendar k) (x : Site k) (t : Rat)
    (u : Owed k) (l : Flights k) :
    (transfer d r x t u l).length ≤ 2*l.length := by
  induction l generalizing x t u with
  | nil => simp [transfer]
  | cons e l ih =>
    rcases e with ⟨b,y⟩
    rw [transfer,List.length_append,List.length_cons]
    let i := admit r u x b
    have p := ih y (depart d r x t b i + d.dist x y) (debit u i)
    have a : (visit d r x t b i y).length ≤ 2 := by cases i <;> simp [visit]
    unfold i at a p
    omega

def drivingBudget (a b : Nat) := b+1+a+b*(2*a+4)+2*b
def stateBudget (a b : Nat) :=
  let j := drivingBudget a b
  4*a+5+(8*j+7+((4*a+6)*a+1+((8*j+8*a+14)*j+1)+1)+1)+1

theorem state_width (d : Data k) (r : Calendar k) {a b : Nat} (h : Controlled d r a)
    (l : Flights k) (len : l.length ≤ b)
    (dates : ∀ e ∈ l, OnlineRTSP.width e.atTime ≤ b) :
    width (poseBits (state d r l)) ≤ stateBudget a b := by
  let j := drivingBudget a b
  have ka := h.dim
  have tm : OnlineRTSP.width (garage k).time ≤ b+1 := by
    simp only [garage,width_zero];omega
  have t : ∀ e ∈ l, OnlineRTSP.width e.atTime ≤ b+1 := fun e m => Nat.le_succ_of_le (dates _ m)
  have price : flightBound a (b+1) l.length ≤ j := by
    have := Nat.mul_le_mul_right (2*a+4) len
    unfold j drivingBudget flightBound;omega
  have clock : OnlineRTSP.width (state d r l).time ≤ j :=
    Nat.le_trans (drive_clock _ _ h tm t) price
  have short : Short j (state d r l).log := by
    rw [state,drive_log]
    simp only [garage,List.nil_append] at tm ⊢
    constructor
    · have := transfer_len d r none 0 (List.finRange k) l
      unfold j drivingBudget;omega
    · intro e m
      exact Nat.le_trans (transfer_stamp h t tm _ m) price
  have due : width ((state d r l).owed.map Fin.val) ≤ (4*a+6)*a+1 := by
    apply Nat.le_trans (sub_width ((drive_owed d r (garage k) l).map Fin.val))
    simp only [garage,finRange_vals]
    exact Nat.le_trans (width_range k)
      (Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (Nat.le_refl _))
  have log := show_entries short
  have mul := Nat.mul_le_mul_right j (show 8*j+8*k+14 ≤ 8*j+8*a+14 by omega)
  have r1 := (rwidth (state d r l).time).2
  have r2 := width_location (state d r l).place
  simp only [poseBits,width_pair,stateBudget]
  unfold j at *
  omega
end OnlineRTSP.Bit
