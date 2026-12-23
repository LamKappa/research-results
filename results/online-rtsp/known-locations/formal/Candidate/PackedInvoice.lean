import Candidate.ReachPrice
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
variable {r : Request} {o : List Nat} {Q Z : Rat} {a : Area} {p : Probe}

structure Invoice where
  raw : Nat
  vertices : Nat
  rays : Nat
  slots : Nat

variable {rows : List Invoice} {projection : Invoice→Nat}

def Invoice.weight (i : Invoice) := coef i.raw
def Invoice.lines (r : Request) (o : List Nat) (i : Invoice) :=
  (translate r i.raw).forms o
def Invoice.charge (r : Request) (o : List Nat) (Q : Rat) (p : Probe) (i : Invoice) :=
  largest ((i.lines r o).map (fun a => p.upper Q a))

theorem peak_le {x : Rat} {xs : List Rat} (b : x≤Z) (h : ∀ a∈xs,a≤Z) :
    peakFrom x xs≤Z := by
  induction xs with
  | nil => exact b
  | cons y l ih =>
    have k := h y (.head _)
    have m := ih (fun _ q => h _ (.tail _ q))
    rw [peakFrom];grind

theorem enough {a : List Fee} {q : Fee → Rat} (live : a≠[])
    (t : ∀ j∈a,q j≤Z) : largest (a.map q)≤Z := by
  cases a with
  | nil => contradiction
  | cons h l =>
    rw [List.map_cons,largest]
    apply peak_le (t h (.head _))
    intro v m
    obtain ⟨j,k,rfl⟩ := List.mem_map.mp m
    exact t j (.tail _ k)

theorem sum_raw (rows : List Invoice) (Q : Rat) (r : Request) (o : List Nat) (p : Probe) :
    payments Q r o (rows.map Invoice.raw) p=
      sumOn rows (fun i => (i.weight:Rat)*i.charge r o Q p) := by
  induction rows with
  | nil => rfl
  | cons h l ih =>
    change (h.weight:Rat)*h.charge r o Q p+payments Q r o (l.map Invoice.raw) p=
      (h.weight:Rat)*h.charge r o Q p+sumOn l (fun i => (i.weight:Rat)*i.charge r o Q p)
    rw [ih]

def principal (rows : List Invoice) := totalN rows Invoice.weight*padding

theorem collected (ok : boundedFees rows projection Invoice.weight n x=true)
    (h : i<n) (fees : ∀ a∈rows,a.charge r o Q p≤priceAt (read (projection a) i)) :
    payments Q r o (rows.map Invoice.raw) p≤
      ((x:Rat)-(principal rows:Rat))/1000000000000 := by
  rw [sum_raw]
  have hh := sumOn_mono rows (g:=fun a => (a.weight:Rat)*priceAt (read (projection a) i))
    (fun a ma => Rat.mul_le_mul_of_nonneg_left (fees a ma) (Rat.natCast_nonneg (a:=a.weight)))
  rw [fee_rat rows projection Invoice.weight i] at hh
  have bd := Rat.natCast_le_natCast.mpr (fee_read ok h)
  unfold principal
  exact Rat.le_trans hh (by grind)

end OnlineRTSP.Deterministic.Columns

