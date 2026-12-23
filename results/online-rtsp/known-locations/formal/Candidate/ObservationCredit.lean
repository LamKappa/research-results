import Candidate.TangentLoss
namespace OnlineRTSP.Refill
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool live anchors left early late : List V}
    {x y z o : V} {g h : Graph V} {e : Edge V} {q R B : Rat}
    {pending : V → Bool}

variable {kind : Bool} {vs base route : List V}

variable {r : V → Rat} {time : Rat} {plan : List V × List V} {W F D : Rat}

variable {δ e0 target a mu base0 totalTime elapsed : Rat} {r' : V → Rat}
variable {T : Episode V}

variable {M u k H cap : Rat} {observed : List Check} {n : Nat}

def keepCredit (H debit observed : Rat) (l : List Check) :=
  (l.map (fun z => z.1+z.2.2-debit)).foldr max (max 0 (H+observed-debit))

theorem top_credit (H debit W : Rat) (l : List Check) :
    let k := keepCredit H debit W l
    0 ≤ k ∧ H+W-debit ≤ k ∧ ∀ x ∈ l, x.1+x.2.2-debit ≤ k := by
  let k := keepCredit H debit W l
  have h := (Route.Tariff.maxFold (l.map (fun z => z.1+z.2.2-debit))
    (max 0 (H+W-debit)) k).mp (show _ ≤ k from Rat.le_refl)
  exact ⟨by have := h.1;grind,by have := h.1;grind,
    fun z m => h.2 _ (List.mem_map.mpr ⟨_,m,rfl⟩)⟩

def shareBefore (M a : Rat) (f : Bool) := if f then M-a else 0

theorem split_credit {W debit : Rat} (nn : 0 ≤ e0) (amount : a=2*e0*observed.length)
    (fits : a ≤ M) (flag : Bool) (H : Rat) :
    shareBefore M a flag*(H+W-debit)+2*e0*sections observed debit ≤
      M*keepCredit H debit W observed := by
  let u := keepCredit H debit W observed
  obtain ⟨p,q,k⟩ := top_credit H debit W observed
  have bound : sections observed debit ≤ (observed.length:Rat)*u := by
    rw [←sumOn_constant];exact sumOn_mono _ k
  have z := Rat.mul_le_mul_of_nonneg_left bound (show 0 ≤ 2*e0 by grind)
  rw [←Rat.mul_assoc _ _ u,←amount] at z
  have m : shareBefore M a flag*(H+W-debit) ≤ (M-a)*u := by
    have v : 0 ≤ M-a := by grind
    unfold shareBefore;split
    · exact Rat.mul_le_mul_of_nonneg_left q v
    · rw [Rat.zero_mul];exact Rat.mul_nonneg v p
  unfold u at *;grind

theorem scaled_term {P w z : Rat} (eq : w*B=min W B) (x : z=ratioStart P q w)
    (a : Rat) :
    2*z*min W B+2*(q-z)*B-a*((1-q)*B+2*z*min W B)=atLoss P a q w*B := by
  rw [←eq,x];dsimp only [atLoss];grind

theorem Scheduled.credit {g : Tour V} (t : Scheduled d pool vs o left r q e0 B time n g)
    (p : 0 < B) (init : 0 ≤ e0) (small : e0 < 1)
    (start : 1-(1-e0)^n ≤ q) (lim : q ≤ 1)
    (nw : 0 ≤ quote d pool o left r time)
    (amount : a=2*e0*n) (fits : a ≤ M) (total : a ≤ 1) (omega : Rat) (nt : 0 ≤ omega)
    (flag : Bool) (H : Rat) :
    let W := quote d pool o left r time
    let P := (1-e0)^n
    let w := min W B/B
    let z := ratioStart P q w
    let k := keepCredit H (q*B) (min W B) g.2
    blended z e0 B W g.2-M*k ≤
      B*upperLoss P a q omega w-shareBefore M a flag*(H+min W B-q*B) := by
  let W := quote d pool o left r time
  let P := (1-e0)^n
  let w := min W B/B
  let z := ratioStart P q w
  have cost := t.charged
  have money := split_credit (observed:=g.2) (W:=min W B) (debit:=q*B)
    init (show a=2*e0*g.2.length by rw [t.reads,amount]) fits flag H
  obtain ⟨v,_,k⟩ := measured_ratio p nw
  obtain ⟨p0,p1⟩ := pow_ratio init small n
  have u := Rat.mul_le_mul_of_nonneg_right (tangent p0 p1 total nt start lim v) (Rat.le_of_lt p)
  have fixed : blended z e0 B W g.2-2*e0*sections g.2 (q*B)=atLoss P a q w*B := by
    rw [←scaled_term (W:=W) (z:=z) k rfl,amount]
    exact cost
  dsimp only;unfold z w W P at *;grind

end OnlineRTSP.Refill
