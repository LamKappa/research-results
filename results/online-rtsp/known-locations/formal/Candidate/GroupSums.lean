import Candidate.StepAccounts
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}
variable {x y o : V} {K : Rat} {l : List V}

variable {g : Graph V}


def areaI (d : Space V) (se : List (Ball V)) (t : Stage V) (g : Graph V) (a : Ball V) :=
  sumOn g (fun e => internalBill d se t e a)

def areaX (d : Space V) (se : List (Ball V)) (t : Stage V) (g : Graph V) :=
  sumOn g (outsideBill d se t)

def crossFees (d : Space V) (se : List (Ball V)) (s t : Stage V) (o : V)
    (g : Graph V) (a : Ball V) :=
  sumOn g (fun p => repairBill d se s t o p a)

def crossing (d : Space V) (se : List (Ball V)) (s t : Stage V) (o : V) (g : Graph V) :=
  sumOn g (extra d se s t o)

def allowance (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (g : Graph V) (a : Ball V) :=
  crossFees d se s t o g a+2*linkPrice d pool se s t o a

def muAt (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V) (a : Ball V) :=
  Price.mu pool (cell d pool se t a) d

def totalPrice (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V) :=
  sumOn (labelList se t) (muAt d pool se t)

theorem internal_identity (d : Space V) (se : List (Ball V)) (s t : Stage V) (o : V) (g : Graph V)
    (a : Ball V) :
    internalUse d se s t o g a = areaI d se t g a + crossFees d se s t o g a := by
  rw [internalUse,sum_flat,areaI,crossFees,←sumOn_add]
  exact sumOn_congr g (fun e _ => inner_item d se s t o e a)

theorem sum_fees (h : Pairing d pool se s t o) (g : Graph V) :
    sumOn (labelList se t) (crossFees d se s t o g)=crossing d se s t o g := by
  unfold crossFees crossing
  rw [commute (labelList se t) g (fun a e => repairBill d se s t o e a)]
  exact sumOn_congr _ (fun _ _ => sum_extra h _)

theorem inside_sum (h : Station d se t) (e : Basis pool se) (g : Graph V) :
    sumOn (labelList se t) (areaI d se t g)+areaX d se t g=sumOn g (fare d) := by
  unfold areaI areaX
  rw [commute (labelList se t) g (fun a p => internalBill d se t p a),←sumOn_add]
  apply sumOn_congr
  intro p _
  rw [sum_inside e h.ok,insideBill,outsideBill];split <;> grind

theorem sum_outside (d : Space V) (se : List (Ball V)) (t : Stage V) (g : Graph V) :
    0 ≤ areaX d se t g ∧ areaX d se t g ≤ sumOn g (fare d) := by
  constructor
  · apply nn_sum
    intro v _;rw [outsideBill];split
    · exact Rat.le_refl
    · exact d.pos ..
  · apply sumOn_mono
    intro v _;rw [outsideBill];split
    · exact d.pos ..
    · exact Rat.le_refl

theorem outside_total (d : Space V) (se : List (Ball V)) (s t : Stage V) (o : V) (g : Graph V) :
    externalUse d se s t o g ≤ areaX d se t g+crossing d se s t o g := by
  rw [externalUse,sum_flat,areaX,crossing,←sumOn_add]
  exact sumOn_mono _ (fun _ _ => outer_item ..)

theorem crossing_limit (h : Geometry d pool o se s t K) (loc : Local pool g) :
    crossing d se s t o g ≤ 2*(2/(ratio-1))*areaX d se t g := by
  rw [crossing,areaX,←sum_left]
  exact sumOn_mono _ (fun p m => extra_limit h p (loc _ m))

theorem sum_cap (h : Pairing d pool se s t o) (g : Graph V) :
    sumOn (labelList se t) (allowance d pool se s t o g)=
      crossing d se s t o g+2*linkSum d pool se s t o := by
  unfold allowance linkSum
  rw [sumOn_add,sum_left,sum_fees h]

theorem Geometry.cell_price (h : Geometry d pool o se s t K)
    (full : ∀ v, v ∈ pool) (cover : pool ⊆ o::l) (last : endpoint o l=o)
    (a : Ball V) (hit : a ∈ labelList se t) :
    muAt d pool se t a ≤ areaI d se t (moves o l) a +
      allowance d pool se s t o (moves o l) a := by
  have p := (contact_iff.mp (h.assembly.center hit)).1
  have z := h.inner_price full (targets:=cell d pool se t a) (h.nd.filter _)
    h.assembly.root (fun _ _ => full _) last p
    (fun _ m => .inr ⟨m,cover (cell_iff.mp m).1⟩)
  rw [rent_root,Rat.zero_add,internal_identity,Rat.add_assoc] at z
  exact z

theorem Geometry.internal_sum (h : Geometry d pool o se s t K)
    (full : ∀ v, v ∈ pool) (cover : pool ⊆ o::l) (last : endpoint o l=o) :
    totalPrice d pool se t + areaX d se t (moves o l) ≤ length d o l+
      crossing d se s t o (moves o l)+2*linkSum d pool se s t o := by
  have p := sumOn_mono _ (h.cell_price full cover last)
  rw [sumOn_add,sum_cap h.assembly] at p
  have q := inside_sum h.assembly.coarse h.assembly.data (moves o l)
  unfold totalPrice length
  grind

end OnlineRTSP.Geo
