import Candidate.Offline2087.Island
import Candidate.Offline2087.Itinerary
namespace Offline2087.Island
open OnlineRTSP OnlineRTSP.Network Quota
variable {C V : Type} [DecidableEq C] [DecidableEq V] (c : Axis C)
    (ports : C → List V) (old : Paint C V) (g : Graph V) (b : V → Bool)

def offered (i : C) := ports i ++ vertices (old i)
def touches (x : V) (i : C) := c.live i && (offered ports old i).any (side g x)
def last (x : V) :=
  let t := c.labels.filter (touches c ports old g x)
  cheapest c.prize (t.headD c.seed) t
def area (i : C) (x : V) := b x && decide (last c ports old g x=i)
def lots : Paint C V := fun i => part g (area c ports old g b i)

def Has (x : V) (i : C) :=
  c.live i=true ∧ ∃ v ∈ offered ports old i, Linked g x v

def Found (need : V → C) :=
  ∀ x, b x=true → ∃ i, Has c ports old g x i ∧ c.rank (need x)≤c.rank i

variable {c ports old g b} {need : V → C} {x y : V} {i : C}
omit [DecidableEq C] in
theorem touches_iff : touches c ports old g x i=true ↔ Has c ports old g x i := by
  simp only [touches,Has,Bool.and_eq_true,List.any_eq_true,iff_link]

theorem maximum (h : c.Good) (v : Has c ports old g x i) :
    let j := last c ports old g x
    Has c ports old g x j ∧ c.rank i≤c.rank j := by
  let l := c.labels.filter (touches c ports old g x)
  have a : i ∈ l := List.mem_filter.mpr ⟨h.full i,touches_iff.mpr v⟩
  let j := last c ports old g x
  have z : c.prize j ≤ c.prize i := cheapest_le c.prize (l.headD c.seed) l (.tail _ a)
  have t : c.rank i≤c.rank j := by
    apply Rat.natCast_le_natCast.mp;unfold Axis.prize at z;grind
  refine ⟨?_,t⟩
  have m : j ∈ l.headD c.seed::l := cheapest_mem ..
  have f : j ∈ l := by
    rcases List.mem_cons.mp m with eq|k
    · rw [eq]
      generalize l=z at a ⊢
      cases z with
      | nil => contradiction
      | cons t z => exact .head _
    · exact k
  exact touches_iff.mp (List.mem_filter.mp f).2

theorem same_time (c : Axis C) (ports : C → List V) (old : Paint C V) (k : Linked g x y) :
    last c ports old g x=last c ports old g y := by
  unfold last touches;rw [const k]

theorem constant (c : Axis C) (ports : C → List V) (old : Paint C V)
    (k : ConstantOn b g) (i : C) : ConstantOn (area c ports old g b i) g := by
  intro e m;rw [area,area,k e m,same_time _ _ _ (joined m)]

theorem Found.assign (h : c.Good) (t : Found c ports old g b need) (r : b x=true) :
    let j := last c ports old g x
    Has c ports old g x j ∧ c.rank (need x)≤c.rank j := by
  obtain ⟨i,p,q⟩ := t x r
  obtain ⟨m,l⟩ := maximum h p
  exact ⟨m,Nat.le_trans q l⟩

variable (c ports old g b)
def extend := Paint.append old (lots c ports old g b)
variable {c ports old g b}

theorem has_extend (i : C) (x : V) (h : x ∈ offered ports old i) :
    x ∈ offered ports (extend c ports old g b) i := by
  rcases List.mem_append.mp h with k|k
  · exact List.mem_append_left _ k
  · exact List.mem_append_right _ (vertices_monotone (List.subset_append_left ..) k)

theorem Found.closed (h : c.Good) (t : Found c ports old g b need)
    (k : ConstantOn b g) (e : Network.even g)
    (v : Paint.Loops c ports old) : Paint.Loops c ports (extend c ports old g b) := by
  have linked (i) (x) (m : area c ports old g b i x=true) :
      c.live i=true ∧ ∃ y ∈ offered ports old i, Linked g x y := by
    simp only [area,Bool.and_eq_true,decide_eq_true_eq] at m
    rw [←m.2];exact (t.assign h m.1).1
  have active (i) (a) (p : a ∈ lots c ports old g b i) : c.live i=true :=
    (linked i a.1 (List.mem_filter.mp p).2).1
  constructor
  · intro i
    have r := v.localRoot i
    have z := constant c ports old k i
    refine ⟨fun x => by rw [extend,Paint.append,odd_join,r.even,lots,part_even z e];rfl,?_⟩
    intro S covered high
    have l : ConstantOn S (old i) := fun _ m => high _ (List.mem_append_left _ m)
    have q : ConstantOn S (lots c ports old g b i) := fun _ m => high _ (List.mem_append_right _ m)
    intro a m
    rcases List.mem_append.mp m with u|u
    · exact r.attached _ covered l _ u
    have a₀ := (List.mem_filter.mp u).2
    obtain ⟨_,y,y₀,j⟩ := linked i a.1 a₀
    have y' : S y=true :=
      (List.mem_append.mp y₀).elim (covered y) (constant_of_attached r.attached covered l y)
    have left : S a.1=true := (j.transport z a₀ q).trans y'
    exact ⟨left,(q _ u).symm.trans left⟩
  · intro i p
    have eq : lots c ports old g b i=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a m;have := active i a m;grind
    rw [extend,Paint.append,v.active _ p,eq,List.nil_append]

theorem Found.served (h : c.Good) (t : Found c ports old g b need)
    (k : ConstantOn b g) (m : b x=true) :
    ∃ i, c.live i=true ∧ c.rank (need x)≤c.rank i ∧
      x ∈ offered ports (extend c ports old g b) i := by
  let i := last c ports old g x
  obtain ⟨⟨a,y,z,p⟩,v⟩ := t.assign h m
  refine ⟨i,a,v,?_⟩
  by_cases q : x=y
  · rw [q];exact has_extend _ _ z
  have r : area c ports old g b i x=true := by simp [area,i,m]
  have u := contact (constant c ports old k i) r p q
  exact List.mem_append_right _ (vertices_monotone (List.subset_append_right ..) u)

end Offline2087.Island
