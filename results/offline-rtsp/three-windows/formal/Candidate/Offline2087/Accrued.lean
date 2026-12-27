import Candidate.Offline2087.BandBudget
namespace Offline2087.Channel
open OnlineRTSP OnlineRTSP.Network Offer Price

/-- This computational constructor chooses the final cell at 1. Outside
the legal domain it returns zero and totalizes the function. -/
def address (x : Rat) : Location :=
  if h : 0≤x ∧ x<1 then
    let z := 30*x
    have b : 0 ≤ z.floor := Rat.le_floor_iff.mpr (by unfold z;rw [Rat.intCast_zero];grind)
    have k : z.floor < 30 := Rat.floor_lt_iff.mpr (by unfold z;rw [Rat.intCast_ofNat];grind)
    have a := Rat.floor_le z
    have e : z < (z.floor:Rat)+1 := by
      have r := Rat.lt_floor_add_one z
      rw [Rat.intCast_add,Rat.intCast_one] at r;exact r
    ⟨z.floor.toNat,z-(z.floor:Rat),by omega,by grind,by grind⟩
  else if x=1 then ⟨29,1,by decide,by decide,by decide⟩
  else ⟨0,0,by decide,by decide,by decide⟩

theorem address_val {x : Rat} (k : 0≤x) (p : x≤1) : (address x).value=x := by
  unfold address
  split
  · have b : 0≤(30*x).floor := Rat.le_floor_iff.mpr (by rw [Rat.intCast_zero];grind)
    simp only [Location.value]
    rw [←Rat.intCast_natCast,Int.toNat_of_nonneg b];grind
  · have : x=1 := by grind
    subst x
    simp only [ite_true];decide +kernel

namespace Layers
variable {V : Type} (L : Layers V)
def used (j : Nat) (s : Slot) := decide (s.tag≤j)
def credit (p : Slot → Bool) (x : V) :=
  sumOn L.slots (fun s => if p s then L.demand s x else 0)
def income (x : V) (j : Nat) := L.credit (used j) x
def rights (x : V) (j : Nat) := address (L.income x j)

variable [DecidableEq V] {L}
theorem Good.credit (h : L.Good) (p : Slot → Bool) (v : V) :
    0≤L.credit p v ∧ L.credit p v≤L.target L.slots v := by
  refine ⟨nn_sum ?_,sumOn_mono _ ?_⟩ <;> intro s m <;>
    have := (h.demand s m v).1 <;> split <;> grind

theorem Good.income (h : L.Good) (v : V) (j : Nat) : values (L.rights v) j=L.income v j := by
  obtain ⟨a,b⟩ := h.credit (used j) v
  apply address_val a
  rw [h.sum] at b
  exact Rat.le_trans b (by split <;> grind)

theorem Good.ordered (h : L.Good) (v : V) : ordered (L.rights v) := by
  have less (j : Nat) : values (L.rights v) j≤values (L.rights v) (j+1) := by
    rw [h.income,h.income]
    apply sumOn_mono
    intro s m
    have := (h.demand s m v).1
    simp only [used,decide_eq_true_eq];split <;> grind
  exact ⟨less 0,less 1⟩

def expenses (L : Layers V) (s : Slot) := collapse L.vs (L.price s)
def bundle (L : Layers V) (p : Slot → Bool) (e : Edge V) :=
  sumOn L.slots (fun s => if p s then L.expenses s e else 0)

theorem Good.nonneg_bundle (h : L.Good) (p : Slot → Bool) (e : Edge V) :
    0 ≤ L.bundle p e := by
  apply nn_sum
  intro s m
  split
  · exact collapse_nn (h.nonneg _ m) _ _
  · exact Rat.le_refl

theorem Good.cut (h : L.Good) (p : Slot → Bool) (S : V → Bool)
    (avoid : ∀ v ∈ L.ports, S v=false) (x : V) (hit : S x=true) :
    2*L.credit p x ≤ boundary (Network.complete L.vs) (L.bundle p) S := by
  let g := Network.complete L.vs
  have interchange (e : Edge V) :
      edgeCut S e (L.bundle p e) =
        sumOn L.slots (fun s => if p s then edgeCut S e (L.expenses s e) else 0) := by
    by_cases d : S e.1=S e.2
    · simp only [edgeCut,ite_eq_left d,ite_self,all_zero]
    · simp only [edgeCut,ite_eq_right d,bundle]
  unfold boundary Layers.credit
  simp only [interchange]
  rw [commute g L.slots (fun e s => if p s then edgeCut S e (L.expenses s e) else 0),←sum_left]
  apply sumOn_mono
  intro s m
  by_cases b : p s=true
  · simp only [ite_eq_left b]
    change 2*L.demand s x ≤ boundary _ (collapse L.vs (L.price s)) _
    rw [boundary_collapse h.full]
    exact h.cuts s m S avoid x hit
  · simp only [ite_eq_right b,Rat.mul_zero,all_zero];exact Rat.le_refl

omit [DecidableEq V] in
theorem split_credit (L : Layers V) (p : Slot → Bool) (v : V) :
    L.credit p v + L.credit (fun s => !(p s)) v=L.target L.slots v := by
  unfold credit target
  rw [←sumOn_add]
  apply sumOn_congr;intro s _
  split <;> grind

theorem bundle_used {j : Nat} (tags : ∀ s ∈ L.slots, s.tag≤3) :
    Tax.before (group L.slots L.expenses) j=L.bundle (used j) ∧
    Tax.beyond (group L.slots L.expenses) j=L.bundle (fun s => !(used j s)) := by
  have g (e : Edge V) (p : Nat → Bool) :
      L.bundle (fun s => p s.tag) e=Tax.sum4 (fun i => if p i then group L.slots L.expenses i e else 0) := by
    have u := group_on L.slots L.expenses e (fun i => if p i then 1 else 0) tags
    have a (r : Rat) (i : Nat) : r*(if p i then 1 else 0) = if p i then r else 0 := by split <;> grind
    simp only [a] at u
    exact u
  constructor <;> funext e
  · rw [show used j=(fun s => decide (s.tag≤j)) from rfl,g e (fun i => decide (i≤j))]
    unfold Tax.before Tax.sum4;grind
  · unfold used
    rw [g e (fun i => !decide (i≤j))]
    unfold Tax.beyond Tax.sum4;grind

end Layers
end Offline2087.Channel
