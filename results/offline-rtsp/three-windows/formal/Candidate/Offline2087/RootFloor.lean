import Candidate.Offline2087.Witness
import Candidate.Offline2087.PriceWords
namespace Offline2087.Root
open OnlineRTSP OnlineRTSP.Network Blocks Quota Lattice


abbrev Color (m : Nat) := Fin (m+1)
def bin (m : Nat) (δ t : Rat) : Color m :=
  ⟨min (t/δ).floor.toNat m,Nat.lt_succ_of_le (Nat.min_le_right ..)⟩
def endAt {m : Nat} (δ : Rat) (i : Color m) := ((i.val:Rat)+1)*δ
def release {n : Nat} (I : Input n) (v : Site n) := match v with
  | none => (0:Rat)
  | some x => I.r x

variable {m n : Nat} {δ t u : Rat}
theorem compare_bin (p : 0<δ) (m : Nat) (h : t≤u) :
    (bin m δ t).val≤(bin m δ u).val := by
  have z := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr p))
  rw [←Rat.div_def,←Rat.div_def] at z
  have := Rat.floor_monotone z
  simp only [bin];omega

theorem end_order (p : 0<δ) (i j : Color m) : endAt δ i≤endAt δ j ↔ i.val≤j.val := by
  constructor
  · intro k
    exact Rat.natCast_le_natCast.mp (Rat.add_le_add_right.mp (Rat.le_of_mul_le_mul_right k p))
  · intro k;exact Rat.mul_le_mul_of_nonneg_right
      (Rat.add_le_add_right.mpr (Rat.natCast_le_natCast.mpr k)) (Rat.le_of_lt p)

theorem bin_clock (a : m+1=1000000) (p : 0<δ) (t₀ : 0≤t) :
    endAt δ (bin m δ t)=Lattice.stamp δ t := by
  let k := (t/δ).floor
  have t₁ : 0≤t/δ := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg t₀ (Rat.le_of_lt (Rat.inv_pos.mpr p))
  have z : 0≤k := Rat.le_floor_iff.mpr (by rw [Rat.intCast_zero];exact t₁)
  have c : (k.toNat:Rat)=(k:Rat) := by rw [←Rat.intCast_natCast,Int.toNat_of_nonneg z]
  have eq : (m:Rat)+1=1000000 := by
    have q := congrArg (fun x : Nat => (x:Rat)) a
    simpa only [Rat.natCast_add,Rat.natCast_ofNat] using q
  change ((↑(min k.toNat m):Rat)+1)*δ = min (((k+1:Int):Rat)*δ) (1000000*δ)
  rw [Rat.intCast_add,Rat.intCast_one,←c,←eq]
  by_cases h : k.toNat≤m
  · rw [Nat.min_eq_left h]
    have v := Rat.mul_le_mul_of_nonneg_right
      (show (k.toNat:Rat)+1≤(m:Rat)+1 from Rat.add_le_add_right.mpr (Rat.natCast_le_natCast.mpr h)) (Rat.le_of_lt p)
    grind
  · rw [Nat.min_eq_right (by omega)]
    have v := Rat.mul_le_mul_of_nonneg_right
      (show (m:Rat)+1≤(k.toNat:Rat)+1 from Rat.add_le_add_right.mpr (Rat.natCast_le_natCast.mpr (by omega)))
      (Rat.le_of_lt p)
    grind

theorem access (I : Input n) (x : Site n) : 0≤release I x := by
  cases x with
  | none => exact Rat.le_refl
  | some v => exact I.release_nn v

theorem static_radius (d : Data n) (x : Site n) : 2*d.dist none x≤tourLength d := by
  let l := (tour d).map some++[none]
  have m : x∈none::l := by
    cases x with
    | none => exact .head _
    | some i =>
      have k : i ∈ tour d := (tour_spec d).1.mem_iff.mpr (List.mem_finRange i)
      exact .tail _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,k,rfl⟩))
  have h := distance_bound (geometry d) x m
  have y : endpoint none l=none := by unfold l;rw [endpoint_join];rfl
  rw [y,(geometry d).symm x none] at h
  change d.dist none x+d.dist none x≤tourLength d at h
  grind

theorem diameter (I : Input n) (x y : Site (coreN I)) : (core I).d.dist x y≤upper I := by
  have v := static_radius (core I).d x
  have w := static_radius (core I).d y
  have a := (core I).d.tri x none y
  rw [(core I).d.symm x none] at a
  have b := (lastDate_spec (core I)).2.1
  unfold upper waitTourCost;grind

def ticket (h x : Rat) : Rat := ((x/h).ceil:Rat)
def priced (I : Input n) (p : 0<upper I) : Space (Site (coreN I)) where
  d x y := ticket (stepSize I) ((core I).d.dist x y)
  pos x y := by
    have k := (lattice_facts p).2.1
    have t := (round_bounds k ((core I).d.dist x y)).1
    have h := (core I).d.nonneg x y
    apply Rat.le_of_mul_le_mul_right _ k
    rw [Rat.zero_mul];exact Rat.le_trans h t
  diag x := by
    have q := (lattice_facts p).2.1
    rw [(core I).d.diag]
    have k : ticket (stepSize I) 0*stepSize I=0 := round_zero _
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ q <;> rw [Rat.zero_mul,k] <;> exact Rat.le_refl
  symm x y := by rw [(core I).d.symm]
  tri x y z := by
    have q := (lattice_facts p).2.1
    apply Rat.le_of_mul_le_mul_right _ q
    rw [Rat.add_mul];exact round_tri q ((core I).d.tri x y z)

end Offline2087.Root
