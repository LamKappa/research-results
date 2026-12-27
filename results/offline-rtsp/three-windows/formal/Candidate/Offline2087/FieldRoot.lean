import Candidate.Offline2087.FirstAllowed
namespace Offline2087.Root
open OnlineRTSP OnlineRTSP.Network Blocks Quota Lattice

abbrev SiteOf {n : Nat} (I : Input n) := Site (coreN I)
abbrev Tag {n : Nat} (m : Nat) (I : Input n) := Color m × SiteOf I
variable {n m : Nat}
def dimension (m : Nat) (I : Input n) := (m+1)*(coreN I+1)
def field (m : Nat) (I : Input n) (p : 0<upper I) : Field (Color m) (SiteOf I) :=
  ⟨sites (coreN I),List.finRange (m+1),priced I p,
    fun x => firstAllowed m (timeGrid I) (release (core I) x)⟩

variable {I : Input n} {p : 0<upper I}
theorem normal (m : Nat) (I : Input n) (p : 0<upper I) : Regular (field m I p) :=
  ⟨all_sites,Bit.unique_sites _,List.mem_finRange,List.nodup_finRange _⟩

theorem rank_eq (p : 0<upper I) (i : Color m) : rank (field m I p) i=i.val := by
  have b : i.val < (List.finRange (m+1)).length := by rw [List.length_finRange];exact i.isLt
  have q := (List.nodup_finRange _).idxOf_getElem i.val b
  rw [List.getElem_finRange] at q;exact q

theorem regular_price (a : m+1=1000000) (p : 0<upper I) :
    (dimension m I:Rat)*stepSize I=upper I := by
  have k := lattice_facts p
  rw [dimension,Rat.natCast_mul,Rat.natCast_add (coreN I),Rat.natCast_ofNat,
    Rat.mul_assoc,k.2.2.1,a,Rat.natCast_ofNat,k.2.2.2]

theorem coins (a : m+1=1000000) (p : 0<upper I) (x y : SiteOf I) :
    ∃ k : Nat, k≤dimension m I ∧ (priced I p).d x y=(k:Rat) := by
  let X := (core I).d.dist x y
  let q := (X/stepSize I).ceil
  have b := (lattice_facts p).2.1
  have n : 0≤q := Rat.intCast_nonneg.mp (show 0≤(priced I p).d x y from (priced I p).pos ..)
  have cast : (priced I p).d x y=(q.toNat:Rat) := by
    rw [←Rat.intCast_natCast,Int.toNat_of_nonneg n];rfl
  refine ⟨q.toNat,?_,cast⟩
  have d := diameter I x y
  rw [←regular_price a p] at d
  have z := (round_le (x:=(core I).d.dist x y) b (dimension m I : Int)).mpr (by
    rw [Rat.intCast_natCast];exact d)
  rw [Rat.intCast_natCast] at z
  apply Rat.natCast_le_natCast.mp
  rw [←cast]
  exact Rat.le_of_mul_le_mul_right z b

theorem grid (a : m+1=1000000) (p : 0<upper I) :
    Grid (field m I p) (dimension m I) (m+1) := by
  refine ⟨normal ..,Nat.le_of_eq List.length_finRange,fun e => coins a p e.1 e.2,?_,
    ⟨⟨0,Nat.succ_pos _⟩⟩⟩
  intro e z
  have b := (lattice_facts p).2.1
  apply rounded_strict (core I).d _ b (core_strict _)
  change fare (field m I p).d e * stepSize I=0
  rw [z,Rat.zero_mul]

theorem dominates (I : Input n) (p : 0<upper I) (x y : SiteOf I) :
    (core I).d.dist x y ≤ (priced I p).d x y*stepSize I :=
  (round_bounds (lattice_facts p).2.1 _).1
end Offline2087.Root
