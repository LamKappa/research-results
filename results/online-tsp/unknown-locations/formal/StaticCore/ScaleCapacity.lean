import StaticCore.Maxflow
namespace OnlineRTSP.Flow
open Network Join

variable {V E : Type}

def common (f : E → Rat) : List E → Nat
  | [] => 1
  | i::l => (f i).den*common f l

def scaled (l : List E) (f : E → Rat) (i : E) :=
  ((common f l:Rat)*f i).floor.toNat

theorem common_positive (f : E → Rat) (l : List E) : 0 < common f l := by
  induction l with
  | nil => exact Nat.zero_lt_succ 0
  | cons i l ih =>
    exact Nat.mul_pos (Nat.pos_of_ne_zero (f i).den_nz) ih

theorem scaled_entry {l : List E} {i : E} (f : E → Rat) (m : i ∈ l) :
    ∃ z : Int, (common f l:Rat)*f i=(z:Rat) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [common,Rat.natCast_mul]
    rcases List.mem_cons.mp m with rfl|m
    · refine ⟨(common f l:Int)*(f i).num,?_⟩
      have e := Rat.num_divInt_den (f i)
      rw [Rat.divInt_eq_div,Rat.intCast_natCast] at e
      have p := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero (f i).den_nz)
      have d : f i*((f i).den:Rat)=((f i).num:Rat) :=
        (congrArg (· * ((f i).den:Rat)) e.symm).trans (Rat.div_mul_cancel (Rat.ne_of_gt p))
      rw [Rat.intCast_mul,Rat.intCast_natCast,←d];grind
    · obtain ⟨z,t⟩ := ih m
      exact ⟨((f a).den:Int)*z,by rw [Rat.mul_assoc,t,Rat.intCast_mul,Rat.intCast_natCast]⟩

theorem integral_capacity {l : List E} {f : E → Rat} (nn : ∀ i ∈ l, 0 ≤ f i) :
    ∀ i ∈ l, cents (scaled l f) i=(common f l:Rat)*f i := by
  intro i m
  obtain ⟨z,e⟩ := scaled_entry f m
  have a : 0 ≤ (z:Rat) := e ▸ Rat.mul_nonneg Rat.natCast_nonneg (nn i m)
  have b := Rat.intCast_nonneg.mp a
  rw [cents,scaled,e,Rat.floor_intCast,←Rat.intCast_natCast,Int.toNat_of_nonneg b]

theorem cost_scale {l : List E} {x : E → Rat} (nn : ∀ i ∈ l, 0 ≤ x i)
    (p : Instance V E) (c : Mask V) :
    Cut.cost p l (cents (scaled l x)) c=(common x l:Rat)*Cut.cost p l x c := by
  unfold Cut.cost
  rw [←bill_scale]
  apply sumOn_congr;intro i m
  simp only [chooseOn,integral_capacity nn i m]

def names (l : List E) := List.finRange l.length

theorem named (l : List E) : (names l).map l.get=l := by
  apply List.ext_getElem
  · simp [names]
  · intro i _ _
    simp [names]

def reindex (p : Instance V E) (l : List E) : Instance V (Fin l.length) :=
  ⟨fun i => p.ends (l.get i),p.target⟩

def indexWeights (l : List E) (x : E → Rat) := fun i => x (l.get i)

theorem cost_names (p : Instance V E) (l : List E) (x : E → Rat) (c : Mask V) :
    Cut.cost (reindex p l) (names l) (indexWeights l x) c=Cut.cost p l x c := by
  have a := sum_map (names l) l.get (chooseOn (cross p c) x)
  rw [named] at a
  exact a.symm

variable [DecidableEq V]

def method (vs : List V) (p : Instance V E) (l : List E) (x : E → Rat) : Cut.Finder V :=
  fun a b =>
    (bitMax vs (reindex p l) (names l) (scaled (names l) (indexWeights l x)) a b).cut

theorem rational_finder {vs : List V} (full : ∀ i, i ∈ vs) (p : Instance V E)
    {l : List E} {x : E → Rat} (nn : ∀ i ∈ l, 0 ≤ x i) :
    Cut.Finds (Cut.cost p l x) (method vs p l x) := by
  have c := capacity_finder (l:=names l) (p:=reindex p l)
    (w:=scaled (names l) (indexWeights l x)) full (List.nodup_finRange _)
  intro a b ne
  obtain ⟨s,t,least⟩ := c a b ne
  refine ⟨s,t,?_⟩
  intro v av bv
  have y := least v av bv
  have k : ∀ i ∈ names l, 0 ≤ indexWeights l x i := fun i _ => nn _ (List.get_mem ..)
  rw [cost_scale k,cost_scale k,cost_names,cost_names] at y
  exact Rat.le_of_mul_le_mul_left y (Rat.natCast_pos.mpr (common_positive _ _))

def detect (vs : List V) : Detector V E :=
  fun p l x => Cut.fromCuts vs (method vs p l x) p l x

theorem detects {vs : List V} (full : ∀ i, i ∈ vs) (nd : vs.Nodup) :
    Detects (detect vs : Detector V E) := by
  intro p l x n
  exact Cut.use_finder full nd p l x n _ (rational_finder full p n)

end OnlineRTSP.Flow
