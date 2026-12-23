import Candidate.StoredExtents
namespace OnlineRTSP.Advance
open Network Deterministic Listing
variable {V : Type} {d : Space V} {pool vs left done : List V}
    {o x y : V} {u v : List V × List V} {r r' : V → Rat}
    {F R L P D B S N Z W H K G Y X q c p a w time now : Rat}
    {inside : Bool} {plan : Option (List V × List V)}
variable {se : List (Geo.Ball V)} {s t : Geo.Stage V}
    {line taken X : List V} {parts rem pairs paid : V→List V}
    {lots : V→Lot} {over : V→Rat} {entry : Test} {z : Record16} {head : Bool} {C : Rat}

def charge (lots : V→Lot) (over : V→Rat) (x : V) := (lots x).assigned (over x)
def elapsed (lots : V→Lot) (over : V→Rat) (x : V) := (lots x).bid+over x
def error (lots : V→Lot) (over : V→Rat) (X : List V) :=
  sumOn X (fun x => (lots x).errorTime (over x))
def debit (lots : V→Lot) (over : V→Rat) (X : List V) :=
  sumOn X (fun x => (lots x).used (over x))
def trim (lots : V→Lot) (X : List V) := sumOn X (fun x => (lots x).saving)
def ringGap (d : Space V) (parts : V→List V) (x : V) := Geo.diameter d (parts x)

structure Settlement (d : Space V) (parts : V→List V) (lots : V→Lot)
    (over : V→Rat) (rem : V→List V) (X taken line : List V) : Prop where
  order : (taken++line).Perm X
  terms : ∀ v∈X,(lots v).Valid
  used : ∀ v∈X,0≤over v
  accounts : ∀ v∈X,over v+via d v v (rem v)≤(lots v).capped+4*ringGap d parts v
  off : ∀ v∈taken,charge lots over v=0

structure Issued (lots : V→Lot) (X : List V) (z : Record16) (entry : Test) (head : Bool) : Prop where
  priced : Deterministic.Covers entry.table head
  valid : entry.table∈priceTables
  test : passes z entry=true
  funds : sumOn X (fun v => (lots v).before)=z.R
  total : z.R≤3/2
  clock : sumOn X (fun v => (lots v).bid)=entry.useTime
  expense : sumOn X (fun v => (lots v).loss)=entry.loss
  listed : sumOn X (fun v => (lots v).initial)=entry.N

theorem Issued.balance (h : Issued lots X z entry head) :
    sumOn X (fun v => (lots v).full)=z.R-entry.useTime+entry.loss := by
  simp only [Lot.nominal,sumOn_add,sum_subtract,h.funds,h.clock,h.expense]

theorem Issued.rest (h : Issued lots X z entry head) (ov : V→Rat) :
    sumOn X (elapsed lots ov)=entry.useTime+debit lots ov X+error lots ov X := by
  unfold elapsed debit error Lot.errorTime
  rw [sumOn_add,sum_subtract,h.clock];grind

theorem Settlement.columns (h : Settlement d parts lots over rem X taken line) :
    0≤trim lots X ∧ 0≤debit lots over X ∧ 0≤error lots over X ∧
    (∀ v∈X,0≤charge lots over v) ∧ (∀ v∈X,charge lots over v≤(lots v).before) := by
  have ok (x : V) (m : x∈X) := Lot.legal (h.terms x m) (h.used x m)
  refine ⟨nn_sum (fun x m => (ok x m).2.2.2.1),nn_sum (fun x m => (ok x m).2.2.2.2.1),
    nn_sum (fun x m => (ok x m).2.2.2.2.2.1),
    fun x m => (ok x m).2.2.2.2.2.2.1,fun x m => (ok x m).2.2.2.2.2.2.2⟩

theorem Settlement.left_total (h : Settlement d parts lots over rem X taken line) :
    sumOn line (charge lots over)=sumOn X (charge lots over) := by
  have e := sum_perm h.order (charge lots over)
  have f := sumOn_congr taken (f:=charge lots over) (g:=fun _ => 0) h.off
  rw [sum_append,f,sum_empty,Rat.zero_add] at e;exact e

theorem Settlement.sums (h : Settlement d parts lots over rem X taken line)
    (input : Issued lots X z entry head) :
    sumOn line (charge lots over)=entry.N-trim lots X-debit lots over X ∧
    sumOn line (charge lots over)≤3/2 := by
  rw [h.left_total]
  refine ⟨?_,Rat.le_trans (sumOn_mono X h.columns.2.2.2.2) (by
    rw [input.funds];exact input.total)⟩
  unfold charge Lot.assigned trim debit
  rw [sum_subtract,sum_subtract,input.listed]

end OnlineRTSP.Advance

