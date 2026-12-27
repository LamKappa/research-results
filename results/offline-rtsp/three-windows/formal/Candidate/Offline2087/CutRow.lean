import Candidate.Offline2087.RowProgram

/-! A commodity's entire cut family is a specification. At a queried
point only the smallest cut for that commodity is actually computed.
Using a variable for each coefficient avoids any adaptive scaling of
separation tolerances. -/
namespace Offline2087.LP
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Polytope
structure Demand (V E : Type) where
  customer : V
  source : V
  goal : E
  link : E → Edge V

namespace Demand
variable {V E : Type} (d : Demand V E)
def network : Join.Instance V E := ⟨d.link,[]⟩
def cut (l : List E) (x : Vec E) := Cut.cost d.network l x
def sep (S : V → Bool) := S d.customer=true ∧ S d.source=false
def validAt (l : List E) (x : Vec E) :=
  ∀ S, d.sep S → 2*x d.goal ≤ d.cut l x S

variable [DecidableEq V] [DecidableEq E]

def halfspace (S : V → Bool) : Plane E :=
  ⟨fun v => (if v=d.goal then 2 else 0) -
    (if Join.cross d.network S v then 1 else 0),0⟩
def allRows (vs : List V) :=
  ((Join.allMasks vs).filter (fun S => S d.customer && !(S d.source))).map d.halfspace
def bestSide (vs : List V) (l : List E) (x : Vec E) :=
  Stored.mincut vs l d.network x d.customer d.source
def worst (vs : List V) (l : List E) (x : Vec E) := d.halfspace (d.bestSide vs l x)

omit [DecidableEq V] in
theorem value_eq {l : List E} (nd : l.Nodup) (m : d.goal ∈ l) (S : V → Bool) (x : Vec E) :
    value l x (d.halfspace S)=2*x d.goal - d.cut l x S := by
  have e : value l x (d.halfspace S)=
      sumOn l (fun v => if d.goal=v then 2*x v else 0) +
      (-1)*d.cut l x S := by
    unfold cut Cut.cost Join.bill
    rw [←sum_left,←sumOn_add]
    apply sumOn_congr
    intro v _
    have a : (if v=d.goal then (2:Int) else 0) =
        (if d.goal=v then 2 else 0) := by grind
    simp only [normal,halfspace,Rat.intCast_sub,a,Join.chooseOn]
    split <;> split <;> simp only [Rat.intCast_ofNat] <;> grind
  rw [e,Payment.sum_one nd m (fun v => 2*x v)]
  grind

omit [DecidableEq V] in
theorem modest_half (S : V → Bool) (v : E) :
    Polytope.mag (normal (d.halfspace S) v) ≤ 2 := by
  unfold Polytope.mag normal halfspace
  dsimp only;split <;> split <;> decide +kernel

theorem all_iff {vs : List V} (full : ∀ v, v ∈ vs) (a : Plane E) :
    a ∈ d.allRows vs ↔ ∃ S, d.sep S ∧ a = d.halfspace S := by
  simp only [allRows,List.mem_map,List.mem_filter,Bool.and_eq_true]
  constructor
  · rintro ⟨S,⟨_,u,v⟩,e⟩
    exact ⟨S,⟨u,by grind⟩,e.symm⟩
  · rintro ⟨S,⟨u,v⟩,rfl⟩
    exact ⟨S,⟨Join.mask_universe full S,u,by simp [v]⟩,rfl⟩

theorem branch {vs : List V} (full : ∀ v, v ∈ vs)
    {l : List E} (nd : l.Nodup) (m : d.goal ∈ l) (x : Vec E) :
    valid l (d.allRows vs) x ↔ d.validAt l x := by
  constructor
  · intro h S q
    have z := h _ ((d.all_iff full _).mpr ⟨S,q,rfl⟩)
    rw [value_eq _ nd m] at z
    change _ ≤ (0:Rat) at z
    grind
  · intro h a p
    obtain ⟨S,q,rfl⟩ := (d.all_iff full a).mp p
    have z := h S q
    rw [value_eq _ nd m]
    change _ ≤ (0:Rat)
    grind

theorem separator {vs : List V} (full : ∀ v, v ∈ vs)
    {l : List E} (nd : l.Nodup) (m : d.goal ∈ l) (ne : d.customer≠d.source)
    {x : Vec E} (nn : ∀ e ∈ l, 0 ≤ x e) :
    d.worst vs l x ∈ d.allRows vs ∧ ∀ a ∈ d.allRows vs,
      value l x a ≤ value l x (d.worst vs l x) ∧ a.limit=(d.worst vs l x).limit := by
  have ok : Cut.Finds (d.cut l x) (Stored.mincut vs l d.network x) := by
    rw [Stored.mincut_eq _ _ _ full]
    exact Flow.rational_finder full _ nn
  obtain ⟨h,k,p⟩ := ok d.customer d.source ne
  have w : d.sep (d.bestSide vs l x) := ⟨h,k⟩
  refine ⟨(d.all_iff full _).mpr ⟨_,w,rfl⟩,?_⟩
  intro a mem
  obtain ⟨S,z,rfl⟩ := (d.all_iff full a).mp mem
  refine ⟨?_,rfl⟩
  have le : d.cut l x (d.bestSide vs l x) ≤ d.cut l x S := p S z.1 z.2
  rw [worst,value_eq _ nd m,value_eq _ nd m];grind

end Demand
end Offline2087.LP
