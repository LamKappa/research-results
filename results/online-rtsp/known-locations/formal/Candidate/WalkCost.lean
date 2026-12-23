import Candidate.WalkLedger
namespace OnlineRTSP.Listing
open Enclose Network
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {N M L : Nat} {T0 : Rat}
variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}
variable {a0 : Station V} {stations rest : List (Station V)}
    {parts : V → List V} {home x y : V} {trace : List (Output V)}

variable {trip tr : Trip V} {total : Rat}

theorem PaidTrip.visits (u : PaidTrip d pool parts π home stations x time flat b H trip total) :
    Drive.Runs d π x time trip.2.1 home trip.1 ∧
    (Drive.done trip.2.1++spare trip.2.2).Perm (stations.flatMap requirements) := by
  induction u with
  | nil x time m H => exact ⟨Drive.move d π x home time,List.Perm.refl _⟩
  | @step a l x t m b h u z _ _ _ hei _ _ ih =>
    refine ⟨(Drive.move d π x a.1 t).thenRun (hei.run.1.thenRun ih.1),?_⟩
    have swap : (Drive.done z.2.1++u.1.2.2).Perm (u.1.2.2++Drive.done z.2.1) :=
      List.perm_append_comm
    have mid := (swap.append_right (spare z.2.2)).append_left (Drive.done u.1.2.1)
    have fin := hei.run.2.append ih.2
    rw [List.flatMap_cons]
    simp only [connect,Drive.done_append,show Drive.done [Drive.go t a.1]=[] from rfl,
      List.nil_append,spare,List.flatMap_cons,List.append_assoc] at mid fin ⊢
    exact mid.trans fin

theorem PaidTrip.count (u : PaidTrip d pool parts π home stations x time flat b H trip total) :
    trip.2.2.length=stations.length := by
  induction u with
  | nil => rfl
  | step _ _ _ ih => exact congrArg Nat.succ ih

omit [DecidableEq V] in
theorem forward_eq (d : Space V) (a : Station V) (l : List (Station V)) (x y : V) :
    driveLength d x y (a::l)=d.d x a.1+driveLength d a.1 y l := by
  simp only [driveLength,List.map_cons,via_step]

theorem PaidTrip.returns (u : PaidTrip d pool parts π home stations x time flat b H trip total) :
    time+driveLength d x home stations+b≤trip.1 := by
  induction u with
  | nil x t m H => simp only [driveLength,List.map_nil,via_nil,Rat.add_zero,goHome];exact Rat.le_refl
  | @step a l x t m b h u z _ _ _ hei _ _ ih =>
    have := hei.waited
    rw [forward_eq];change _ ≤ z.1;grind

omit [DecidableEq V] in
theorem rings_cons (d : Space V) (a : Station V) (l : List (Station V))
    (p : Output V) (z : List (Output V)) :
    rings d (a::l) (p::z)=via d a.1 a.1 p.1.2.2+rings d l z := rfl

theorem PaidTrip.tally (u : PaidTrip d pool parts π home stations x time flat b H trip total) :
    trip.1-(time+driveLength d x home stations+b)+rings d stations trip.2.2 ≤
      sizeOfList stations-rewards trip.2.2+leakage d parts stations := by
  induction u with
  | nil x t m H =>
    change t+d.d x home-(t+driveLength d x home []+0)+0≤0-0+0
    rw [driveLength,List.map_nil,via_nil];grind
  | @step a l x t m b h u z _ _ _ hei _ _ ih =>
    have := hei.charge
    rw [forward_eq,size_cons]
    change z.1-(t+(d.d x a.1+driveLength d a.1 home l)+b)+rings d (a::l) (u::z.2.2) ≤
      a.2.2.1+sizeOfList l-(earned u+rewards z.2.2)+(leak d (parts a.1) a+leakage d parts l)
    rw [rings_cons];grind

theorem PaidTrip.clocks (u : PaidTrip d pool parts π home stations x time flat b H trip total) :
    Clocked b (journal trip.2.2) := by
  induction u with
  | nil => intro x m;contradiction
  | @step a l x t m b h u z _ _ _ hei _ _ ih =>
    intro j k
    change j∈audit u::journal z.2.2 at k
    rcases List.mem_cons.mp k with rfl|w
    · exact fun e m => (hei.real e m).1
    · exact (ih j w).weaken hei.clock.2.1

theorem PaidTrip.earned_total (u : PaidTrip d pool parts π home stations x time flat b H trip total)
    (scope : Common Z (journal trip.2.2)) (nn : 0≤Z) (past : Covered b H Z (journal trip.2.2)) :
    total ≤ rewards trip.2.2+Z := by
  induction u with
  | nil x t m H =>
    have y := covered_empty past
    change nextBill m 0 0 H 0 ≤ 0+Z
    rw [first_charge,amount,ite_eq_left rfl,risk];grind
  | @step a l x t m b h u z _ due nextCost hei rec0 p ih =>
    change Common Z (audit u::journal z.2.2) at scope
    change Covered b h Z (audit u::journal z.2.2) at past
    have next : Covered u.2.2.1 u.2.2.2.1 Z (journal z.2.2) := by
      rcases hei.uses with g|⟨k,j⟩
      · exact onto_tail scope rec0.clocks hei.clock.1 nn past g
      · rw [k,j];exact fun _ w => past _ (.skip w)
    rw [Common] at scope
    have v := ih scope.2 next
    change due≤earned u+rewards z.2.2+Z
    grind

theorem Executes.paid (u : Executes d pool parts π home stations x time false b 0 trip)
    (scope : Common Z (journal trip.2.2)) (nn : 0≤Z) (fund : 0≤b) :
    target (sizeOfList stations) b 0 (lead stations)-Z-risk b ≤ rewards trip.2.2 := by
  have pay := u.earned_total scope nn (from_zero scope u.clocks fund nn)
  have initial : amount false 0 (sizeOfList stations) b 0 (lead stations)=
      target (sizeOfList stations) b 0 (lead stations) := by
    by_cases z : sizeOfList stations=0
    · rw [amount,ite_eq_left z,target,z,Rat.zero_mul]
    · rw [amount,ite_eq_right z,ite_eq_right (by decide),ite_eq_left hold_positive]
  change nextBill false (sizeOfList stations) b 0 (lead stations) ≤ _ at pay
  rw [first_charge,initial] at pay;grind

end OnlineRTSP.Listing

