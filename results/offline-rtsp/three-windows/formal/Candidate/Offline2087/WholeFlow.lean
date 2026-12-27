import Candidate.Offline2087.Invoice

/-! Joint procurement: both the odd-cut repair and the price integral
are applied to the same four channels, not independent certificates. -/
namespace Offline2087.Offer.Flow
open OnlineRTSP OnlineRTSP.Network
variable {V : Type} (f : Flow V)

def combined (e : Edge V) := Tax.sum4 (fun i => f.Z i e)
def fullFund := Payment.issue f.links f.combined
def later (j : Nat) := Payment.issue f.links (Tax.beyond f.Z j)
def sooner (j : Nat) := Payment.issue f.links (Tax.before f.Z j)
def time (j : Nat) := if j=0 then Tail.t₀ else if j=1 then Tail.t₁ else Tail.t₂

theorem split_amount (j : Nat) (e : Edge V) :
    f.combined e = Tax.before f.Z j e + Tax.beyond f.Z j e := by
  unfold combined Tax.before Tax.beyond Tax.sum4;grind

theorem split_boundary (j : Nat) (S : V → Bool) :
    boundary f.links f.combined S = boundary f.links (Tax.before f.Z j) S +
      boundary f.links (Tax.beyond f.Z j) S := by
  unfold boundary
  rw [←sumOn_add]
  apply sumOn_congr;intro e _
  rw [split_amount _ j]
  unfold edgeCut;split <;> grind

variable {f}

theorem Data.combined_nn (t : f.Data) (e : Edge V) (h : e ∈ f.links) : 0 ≤ f.combined e := by
  have d := t.cuts 0 (by decide)
  rw [split_amount _ 0];exact Rat.add_nonneg (d.en _ h) (d.ln _ h)

theorem Data.no_port (t : f.Data) (S : V → Bool)
    (free : ∀ x ∈ f.ports, S x=false) {v : V} (m : v ∈ f.vs) (x : S v=true) :
    2 ≤ boundary f.links f.combined S := by
  have p := (t.cuts 0 (by decide)).cross S free v m x
  rw [split_boundary _ 0];grind

theorem Data.full_pay (t : f.Data) : pay f.links f.combined f.w ≤ 1 := by
  have e : pay f.links f.combined f.w =
      Tax.sum4 (fun j => pay f.links (f.Z j) f.w) := by
    have s := Tax.sum4_bill f.links f.Z (fun _ => 1) f.w
    simp only [Rat.mul_one] at s
    exact s
  rw [e]
  exact Rat.le_trans (Tax.sum4_mono t.cap) (by decide +kernel)

theorem Data.later_pay (t : f.Data) (j : Nat) (hj : j<3) :
    pay f.links (Tax.beyond f.Z j) f.w ≤ 1-time j := by
  let z := fun i => if j<i then (1:Rat) else 0
  have e : pay f.links (Tax.beyond f.Z j) f.w =
      Tax.sum4 (fun k => pay f.links (f.Z k) f.w*z k) := by
    rw [←Tax.sum4_bill]
    apply sumOn_congr;intro u _
    have a (k) : f.Z k u*z k = (if j<k then f.Z k u else 0) := by
      unfold z;split <;> grind
    simp only [a,Tax.beyond]
  rw [e]
  apply Rat.le_trans (Tax.sum4_mono (f:=fun k => pay f.links (f.Z k) f.w*z k)
    (h:=fun k => Tax.β k*z k) (fun k h => Rat.mul_le_mul_of_nonneg_right (t.cap _ h)
      (by unfold z;split <;> grind)))
  unfold z
  match j with
  | 0 | 1 | 2 => decide +kernel
  | _+3 => omega

theorem Data.sooner_pay (t : f.Data) (j : Nat) (hj : j<3) :
    pay f.links (Tax.before f.Z j) f.w ≤ time j := by
  let z := fun i => if j<i then (0:Rat) else 1
  have e : pay f.links (Tax.before f.Z j) f.w =
      Tax.sum4 (fun k => pay f.links (f.Z k) f.w*z k) := by
    rw [←Tax.sum4_bill]
    apply sumOn_congr;intro u _
    have a (k) : f.Z k u*z k = (if j<k then 0 else f.Z k u) := by
      unfold z;split <;> grind
    simp only [a,Tax.before]
  rw [e]
  apply Rat.le_trans (Tax.sum4_mono (f:=fun k => pay f.links (f.Z k) f.w*z k)
    (h:=fun k => Tax.β k*z k) (fun k h => Rat.mul_le_mul_of_nonneg_right (t.cap _ h)
      (by unfold z;split <;> grind)))
  unfold z
  match j with
  | 0 | 1 | 2 => decide +kernel
  | _+3 => omega

variable [DecidableEq V]

theorem Data.fractional (t : f.Data) :
    Fractional f.vs f.ports f.r f.links f.combined := by
  refine ⟨(t.cuts 0 (by decide)).loc,t.combined_nn,?_⟩
  intro p h
  have cross (i : V) (m : i ∈ p.free) : 2 ≤ boundary f.links f.combined (isClass p i) := by
    obtain ⟨v,u,e⟩ := h.used i m
    apply t.no_port _ _ u (decide_eq_true e)
    intro a q
    have ne : p.label a ≠ i := by
      rw [h.rootLabel _ q];intro z;exact h.excluded (z ▸ m)
    exact decide_eq_false ne
  have v := sumOn_mono p.free cross
  unfold boundary at v
  rw [sumOn_constant,commute] at v
  have w := sumOn_mono f.links (fun e m => two_sides p h.distinct e (t.combined_nn e m))
  rw [sum_scale] at w
  exact Rat.le_of_mul_le_mul_right (Rat.le_trans v w) (by grind : (0:Rat)<2)

theorem Data.cheap (t : f.Data) : f.M ≤ 1 :=
  Rat.le_trans (forest_cost t.fractional t.home t.incl t.clean t.length) t.full_pay

def port (f : Flow V) (v : V) := decide (v ∈ f.ports)
theorem Data.residue (t : f.Data) (all : ∀ v, v ∈ f.vs) (j : Nat) (k : j<3) :
    Payment.Residue f.port (fun v => Price.values (f.Y v) j) (f.later j) := by
  have a := t.cuts j k
  refine ⟨Payment.issue_funded a.ln,?_⟩
  intro S h v m
  have p := (a.cross S (fun x u => h x (decide_eq_true u)) v (all _) m).2
  rw [later,Payment.issue_mass,Price.values];grind

theorem Data.facility (t : f.Data) (all : ∀ v, v ∈ f.vs) {tree : Graph V}
    (connect : Covers f.ports [f.r] tree) : Payment.Base f.port f.fullFund tree f.r := by
  refine ⟨decide_eq_true t.home,Payment.issue_funded t.combined_nn,?_,?_⟩
  · rintro S h ⟨v,m⟩
    rw [fullFund,Payment.issue_mass]
    exact t.no_port S (fun x u => h x (decide_eq_true u)) (all v) m
  · rintro S q ⟨v,h,u⟩
    apply Classical.byContradiction
    intro bad
    have closed : ConstantOn (fun x => !(S x)) tree := by
      intro e m
      have no := fun z => bad ⟨e,m,z⟩
      unfold Payment.crosses at no;grind
    have z := connect _ (by intro i a;obtain rfl := List.mem_singleton.mp a;rw [q];rfl)
      closed _ (of_decide_eq_true h)
    rw [u] at z;contradiction

end Offline2087.Offer.Flow
