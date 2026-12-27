import Candidate.Offline2087.FieldRoot
namespace Offline2087.Root
open OnlineRTSP OnlineRTSP.Network Blocks Quota Lattice

variable {n m : Nat}
def name (m : Nat) (δ : Rat) (v : Hop n) := (bin m δ v.departure, v.src,v.dst)
def graph (m : Nat) (I : Input n) (xs : Orders I) :=
  (traceSteps I xs).map (name m (timeGrid I))
def chrono (I : Input n) (i : Color m) := endAt (timeGrid I) i

theorem starts (I : Input n) (v : Site n) (t : Rat) (l : List (Fin n)) :
    ∃ e ∈ journey I v t l, e.src=v ∧ e.departure=t := by
  cases l <;> exact ⟨_,.head _,rfl,rfl⟩

theorem each_client (I : Input n) (v : Site n) (t : Rat) (l : List (Fin n)) {x : Fin n}
    (m : x∈l) : ∃ e ∈ journey I v t l, e.src=some x ∧ I.r x≤e.departure := by
  induction l generalizing v t with
  | nil => contradiction
  | cons y l ih =>
    rw [journey]
    let z := max (t+I.d.dist v (some y)) (I.r y) + I.d.work y
    rcases List.mem_cons.mp m with rfl|k
    · obtain ⟨e,a,c,u⟩ := starts I (some x) z l
      exact ⟨e,.tail _ a,c,by rw [u];unfold z;have := I.d.work_nonneg x;grind⟩
    obtain ⟨e,a,c,u⟩ := ih (some y) z k
    exact ⟨e,.tail _ a,c,u⟩

theorem departs (I : Input n) (v : Site n) (t : Rat) (l : List (Fin n)) :
    (journey I v t l).Pairwise (fun x y => x.departure≤y.departure) := by
  induction l generalizing v t with
  | nil => exact List.pairwise_singleton _ _
  | cons y l ih =>
    rw [journey]
    refine List.pairwise_cons.mpr ⟨?_,ih _ _⟩
    intro e m
    have z := (journey_range I _ _ _ e m).1
    change t≤e.departure
    have := I.d.work_nonneg y;have := I.d.nonneg v (some y)
    grind

theorem trail (I : Input n) (v : Site n) (t : Rat) (l : List (Fin n)) :
    Trail v ((journey I v t l).map (fun e => (e.src,e.dst))) none := by
  induction l generalizing v t with
  | nil => exact .step (.nil _)
  | cons x l ih => rw [journey,List.map_cons];exact .step (ih ..)

variable {I : Input n} {xs : Orders I} {p : 0<upper I} {i : Color m}
theorem service (p : 0<upper I) (u : Full xs) (x : SiteOf I) :
    ∃ i : Color m, rank (field m I p) ((field m I p).due x)≤rank (field m I p) i ∧
      x ∈ vertices (paint (graph m I xs) i) := by
  have e : ∃ v ∈ traceSteps I xs, v.src=x ∧ release (core I) x ≤ v.departure := by
    cases x with
    | none =>
      obtain ⟨v,b,y,d⟩ := starts (core I) none 0 xs
      exact ⟨v,b,y,by rw [d];exact Rat.le_refl⟩
    | some x => exact each_client (core I) none 0 xs (u.mem_iff.mpr (List.mem_finRange x))
  obtain ⟨v,y,t,h⟩ := e
  have k : name m (timeGrid I) v ∈ graph m I xs := List.mem_map.mpr ⟨_,y,rfl⟩
  exact ⟨bin m (timeGrid I) v.departure,by rw [rank_eq,rank_eq];exact can_depart (lattice_facts p).1 m h,
    (vertex_iff ..).mpr ⟨_,inpaint k,.inl t⟩⟩

theorem whole (p : 0<upper I) (m : Nat) (xs : Orders I) :
    Blocks.total (field m I p) (graph m I xs)*stepSize I=wholeCost I xs := by
  rw [Blocks.total,Rent.amount,graph,sum_map,←sum_scale]
  rfl

theorem suffix_price (a : m+1=1000000) (p : 0<upper I) (xs : Orders I) (i : Color m) :
    Blocks.suffix (field m I p) (graph m I xs) i*stepSize I=lateCost I xs (chrono I i) := by
  rw [Blocks.suffix,graph,sum_map,←sum_scale]
  apply sumOn_congr
  intro v k
  have t : 0≤v.departure := (journey_range (core I) none 0 xs _ k).1
  have u := (lattice_facts p).1
  rw [rank_eq,rank_eq,Lattice.due,←bin_clock a u t,chrono]
  simp only [end_order u]
  change (if i.val≤(bin m (timeGrid I) v.departure).val then _ else 0)*_=_
  split
  · rfl
  · exact Rat.zero_mul _

theorem sorted (p : 0<upper I) (m : Nat) (xs : Orders I) :
    (graph m I xs).Pairwise (fun e t => e.1.val≤t.1.val) := by
  rw [graph,List.pairwise_map]
  exact (departs (core I) none 0 xs).imp (fun h => compare_bin (lattice_facts p).1 m h)

end Offline2087.Root
