import Candidate.Offline2087.PhaseArea

/-! Pass from time slices to four aggregate channels, with the same
nonnegative common multiplier on all the signed terms. -/
namespace Offline2087.Offer
open OnlineRTSP OnlineRTSP.Network Price

abbrev BranchCode := Nat × Nat × Nat
def codes (i : Nat) :=
  (List.range (i+1)).flatMap fun k =>
    (List.range (i+1)).flatMap fun l => [(k,l,0),(k,l,1)]
def unitPrice (i : Nat) (x y : Column) (u : BranchCode) :=
  discount i u.2.2*quote i u.1 u.2.1 (values x) (values y)
def rateCode (i : Nat) (x y : Column) :=
  cheapest (fun t => -unitPrice i x y t) (0,0,0) (codes i)
def ceiling (i : Nat) (x y : Column) := unitPrice i x y (rateCode i x y)

theorem codes_iff (i : Nat) (u : BranchCode) :
    u ∈ codes i ↔ u.1 ≤ i ∧ u.2.1 ≤ i ∧ (u.2.2=0 ∨ u.2.2=1) := by
  rcases u with ⟨k,l,m⟩
  simp only [codes,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq]
  constructor
  · rintro ⟨j,t,h,g,d⟩;grind
  · rintro ⟨a,b,z⟩;exact ⟨k,by omega,l,by omega,by grind⟩

theorem ceiling_capped (i : Nat) (x y : Column) :
    Tax.capped i x y (ceiling i x y) := by
  have m : rateCode i x y ∈ (0,0,0)::codes i := cheapest_mem ..
  have n : rateCode i x y ∈ codes i := by
    rcases List.mem_cons.mp m with h|k
    · rw [h,codes_iff];simp
    · exact k
  obtain ⟨a,b,_⟩ := (codes_iff ..).mp n
  exact ⟨_,a,_,b,(rateCode i x y).2.2,Rat.le_refl⟩

theorem price_le {i : Nat} {x y : Column} {p : Rat} (h : Tax.capped i x y p) :
    p ≤ ceiling i x y := by
  obtain ⟨k,u,l,v,m,z⟩ := h
  let t := if m=0 then 0 else 1
  have e : discount i m=discount i t := by unfold discount priceFactor t;grind
  rw [e] at z
  have mem : (k,l,t) ∈ codes i := (codes_iff ..).mpr ⟨u,v,by unfold t;split <;> simp⟩
  have a := cheapest_le (fun t => -unitPrice i x y t) (0,0,0) (codes i) (.tail _ mem)
  change -ceiling i x y ≤ -(discount i t*quote i k l (values x) (values y)) at a
  grind

variable {V W : Type}

def group (u : List Slot) (X : Slot → Edge V → Rat) (i : Nat) (e : Edge V) :=
  sumOn u (fun s => if s.tag=i then X s e else 0)

def edgePrice (Y : V → Column) (i : Nat) (e : Edge V) := ceiling i (Y e.1) (Y e.2)

theorem group_on (u : List Slot) (X : Slot → Edge V → Rat) (e : Edge V)
    (r : Nat → Rat) (tags : ∀ s ∈ u, s.tag ≤ 3) :
    sumOn u (fun s => X s e*r s.tag) = Tax.sum4 (fun i => group u X i e*r i) := by
  induction u with
  | nil =>
    change (0:Rat) = 0*r 0+0*r 1+0*r 2+0*r 3;grind
  | cons s u ih =>
    have p := tags s (.head _)
    have k := ih (fun t m => tags t (.tail _ m))
    change X s e*r s.tag+sumOn u _ = _
    rw [k]
    simp only [Tax.sum4,group,sumOn,List.foldr_cons]
    have a : s.tag=0 ∨ s.tag=1 ∨ s.tag=2 ∨ s.tag=3 := by omega
    rcases a with h|h|h|h <;> rw [h] <;> simp (config:={decide:=true}) only <;> grind

theorem group_bill (u : List Slot) (X : Slot → Edge V → Rat) (l : Graph V)
    (r : Nat → Edge V → Rat) (w : Edge V → Rat) (tags : ∀ s ∈ u, s.tag ≤ 3) :
    sumOn u (fun s => sumOn l (fun e => X s e*w e*r s.tag e)) =
      Tax.exposure l (group u X) r w := by
  rw [commute u l (fun s e => X s e*w e*r s.tag e)]
  apply sumOn_congr
  intro e _
  have k := group_on u X e (fun i => r i e) tags
  rw [←k,←sum_scale]
  exact sumOn_congr _ (fun _ _ => by grind)

theorem gross_bill (u : List Slot) (X : Slot → Edge V → Rat) (l : Graph V)
    (h : Rat) (w : Edge V → Rat) (covers0 : covers 0 u) (hp : 0 < h)
    (ad : ∀ s ∈ u, Phase s.tag h s.clock)
    (cap : ∀ s ∈ u, pay l (X s) w ≤ s.amount) :
    sumOn u (fun s => sumOn l (fun e => X s e*w e*basic s.tag h s.clock)) ≤
      1-Tail.A/h := by
  apply Rat.le_trans _ (basic_fee _ _ covers0 hp)
  apply sumOn_mono
  intro s m
  rw [sum_scale]
  exact Rat.mul_le_mul_of_nonneg_right (cap s m) (Rat.le_trans
    (show 0 ≤ Tail.low by decide +kernel) (ad s m).basic_bounds.1)

theorem billed (u : List Slot) (X : Slot → Edge V → Rat) (l : Graph V)
    (h : Rat) (w : Edge V → Rat) (r : Nat → Edge V → Rat) (tags : ∀ s ∈ u, s.tag ≤ 3) :
    sumOn u (fun s => sumOn l (fun e => X s e*w e*(basic s.tag h s.clock+fraction h*r s.tag e))) =
      sumOn u (fun s => sumOn l (fun e => X s e*w e*basic s.tag h s.clock)) +
      fraction h*Tax.exposure l (group u X) r w := by
  rw [←group_bill _ _ _ _ _ tags,←sum_left,←sumOn_add]
  apply sumOn_congr;intro s _
  rw [←sum_left,←sumOn_add]
  exact sumOn_congr _ (fun _ _ => by grind)

end Offline2087.Offer
