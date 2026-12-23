import Candidate.IntegerFaces
namespace OnlineRTSP.Polytope

def frac (x : Rat) := x-(x.floor:Rat)
def district (b : Nat) (x : Rat) := (frac x*b).floor.toNat

theorem frac_size (x : Rat) : 0 ≤ frac x ∧ frac x < 1 := by
  have a := Rat.floor_le x
  have q := Rat.lt_floor_add_one x
  rw [Rat.intCast_add,Rat.intCast_one] at q
  unfold frac;grind

theorem district_size {b : Nat} (hi : 0 < b) (x : Rat) :
    district b x < b ∧
    (district b x:Rat) ≤ frac x*b ∧ frac x*b < (district b x:Rat)+1 := by
  have p := Rat.natCast_pos.mpr hi
  have a := Rat.mul_nonneg (frac_size x).1 (Rat.le_of_lt p)
  have f : 0 ≤ (frac x*b).floor := Rat.le_floor_iff.mpr a
  have eq : (district b x:Rat)=((frac x*b).floor:Rat) := by
    rw [district,←Rat.intCast_natCast,Int.toNat_of_nonneg f]
  have k := Rat.mul_lt_mul_of_pos_right (frac_size x).2 p
  have n := Rat.floor_le (frac x*b)
  have q := Rat.lt_floor_add_one (frac x*b)
  rw [Rat.intCast_add,Rat.intCast_one] at q
  rw [←Rat.natCast_lt_natCast,eq]
  grind

theorem same_district {b : Nat} (hi : 0 < b) {x y : Rat}
    (e : district b x=district b y) : mag ((frac x-frac y)*b) ≤ 1 := by
  have a := district_size hi x
  have c := district_size hi y
  rw [e] at a
  unfold mag;grind

variable {I : Type}

def name (b : Nat) (z : Vec I) : List I → Nat
  | [] => 0
  | i::l => district b (z i)+b*name b z l

theorem names_small {b : Nat} (hi : 0 < b) (z : Vec I) (l : List I) :
    name b z l < b^l.length := by
  induction l with
  | nil => rw [name,List.length_nil,Nat.pow_zero];omega
  | cons i l ih =>
    rw [name,List.length_cons,Nat.pow_succ,Nat.mul_comm _ b]
    have le := Nat.mul_le_mul_left b (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at le
    have e := (district_size hi (z i)).1
    omega

theorem names_agree {b : Nat} (hi : 0 < b) {z y : Vec I} {l : List I}
    (e : name b z l=name b y l) : ∀ i ∈ l, district b (z i)=district b (y i) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [name,name] at e
    have first := congrArg (· % b) e
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (district_size hi _).1,Nat.mod_eq_of_lt (district_size hi _).1] at first
    have r : name b z l=name b y l := by
      rw [first] at e
      exact Nat.eq_of_mul_eq_mul_left hi (Nat.add_left_cancel e)
    intro j m
    rcases List.mem_cons.mp m with rfl|m
    · exact first
    · exact ih r j m

theorem indices_collide (f : Nat → Nat) {N : Nat} (bound : ∀ n, f n<N) :
    ∃ i j : Nat, i < j ∧ j ≤ N ∧ f i=f j := by
  classical
  apply Classical.byContradiction
  intro uniq
  let ns := List.range (N+1)
  have inj : (ns.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    change f ns[i] ≠ f ns[j]
    intro eq
    simp only [ns,List.getElem_range] at eq
    unfold ns at hj;rw [List.length_range] at hj
    exact uniq ⟨i,j,lt,by omega,eq⟩
  have subset : ns.map f ⊆ List.range N := by
    intro i m;obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    exact List.mem_range.mpr (bound j)
  have too := List.Nodup.length_le_of_subset inj subset
  simp [ns] at too;omega

theorem box_collision (z : Vec I) (l : List I) {b : Nat} (hi : 0 < b) :
    ∃ i j : Nat, i < j ∧ j ≤ b^l.length ∧
      ∀ v ∈ l, mag ((frac ((j:Rat)*z v)-frac ((i:Rat)*z v))*b) ≤ 1 := by
  obtain ⟨i,j,lt,u,e⟩ := indices_collide (fun n => name b (scale (n:Rat) z) l)
    (N:=b^l.length) (fun _ => names_small hi _ _)
  exact ⟨i,j,lt,u,fun v m => same_district hi (names_agree hi e.symm v m)⟩

end OnlineRTSP.Polytope
