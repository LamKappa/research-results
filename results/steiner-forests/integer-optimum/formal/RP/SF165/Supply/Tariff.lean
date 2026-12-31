import RP.SF165.Supply.Dues
import RP.SF165.Supply.Books

/-! The existing four-column rate certificate is evaluated on the
actual occurrence list. Every chosen vector has a single scaling over
all occurrences and the total is its gross owner entitlement. -/
namespace R65.Supply.Pins
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Era (word sumOver sums nonnegative_sum frozen residual_price label_bill)
open R67.Net (tag)
open R65.Supply.Transport (Trace Frame)
open scoped Classical
variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    [QCode V] [QCode E] [QCode D]
    {g : Net V E D} {P F A W : Finset E} {H R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {U J : Finset V} {x v z : V} {e : E} {d : D} {r : Era V E}
    {i j : Mask D} {I B S : Finset (Mask D)} {Y₀ : Finset (V × V)}
    {s : Mask D → ℚ} {τ : ℚ} {b : ListOf D} {full : Bool}

open R67.Era (Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub profile profile_total classify)
open R67.Era.Season (Scene timely)
variable [q₀ : R67.Era.Season.Precision] {c : Scene g P F h Y T}
    {L : Finset E} {α : Mask D → Bool} {z₀ : Finset V → ℚ} {o : Occ V E}

open R65.Rate (Span)
open R67.Price (SlotType)

def span (c : Scene g P F h Y T) (R : Finset D) (i : Mask D) : Span :=
  let w := profile g F (support F c.paths R) T i
  ⟨w.one,w.across,w.away,w.many,Era.profile_good⟩

def column (c : Scene g P F h Y T) (R : Finset D) (U : Finset V) :=
  classify g F (support F c.paths R) U

def flex (g : Net V E D) (P : Finset E) (h : History E) (s : Mask D → ℚ) (i : Mask D) :=
  decide (flexible g P h s i)

def fullDues (c : Scene g P F h Y T) (R : Finset D) (s : Mask D → ℚ) (i : Mask D) :=
  Dues.income (span c R i) (s i) (Pricing.fraction g P h i) (flex g P h s i)
def G (c : Scene g P F h Y T) (R : Finset D) (s : Mask D → ℚ) (i : Mask D) :=
  (span c R i).gainG (s i) (Pricing.fraction g P h i)
def gapA (c : Scene g P F h Y T) (R : Finset D) (i : Mask D) :=
  (span c R i).gainA (Pricing.fraction g P h i)
def gapU (c : Scene g P F h Y T) (R : Finset D) (i : Mask D) :=
  (span c R i).gainU (Pricing.fraction g P h i)

def alter (c : Scene g P F h Y T) (R : Finset D) (s : Mask D → ℚ) (full : Bool) (i : Mask D) :=
  full && (flex g P h s i && Dues.takeAlt (span c R i) (s i) (Pricing.fraction g P h i))

def dues (c : Scene g P F h Y T) (R : Finset D) (s : Mask D → ℚ) (full : Bool) (i : Mask D) :=
  if full then fullDues c R s i else (span c R i).single+G c R s i

def tariffs (c : Scene g P F h Y T) (R : Finset D) (s : Mask D → ℚ) (full : Bool)
    (i : Mask D) : SlotType → ℚ :=
  if full then Dues.tags (span c R i) (s i) (Pricing.fraction g P h i) (flex g P h s i)
  else Dues.long (span c R i) (s i-Pricing.fraction g P h i)

def enter (c : Scene g P F h Y T) (R : Finset D) (s : Mask D → ℚ) (i : Mask D) :=
  flexible g P h s i ∧ 0 < G c R s i

def charge (c : Scene g P F h Y T) (R : Finset D) (s : Mask D → ℚ) (full : Bool)
    (S : Finset (Mask D)) (U : Finset V) :=
  if word g U ∈ S then Cfg.phys * tariffs c R s full (word g U) (column c R U) else 0

omit [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem span_time (c : Scene g P F h Y T) (R : Finset D) (i : Mask D) :
    (span c R i).total = g.publicTime P h i :=
  profile_total c.clock i (support F c.paths R)

omit [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem span_one (c : Scene g P F h Y T) (R : Finset D) (i : Mask D) :
    (span c R i).single=total (timesOf g T i) (fun o => if weight g F o=1 then 1 else 0) :=
  Era.profile_one .. 

omit [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem span_other (c : Scene g P F h Y T) (R : Finset D) (i : Mask D) :
    (span c R i).other=total (timesOf g T i)
      (fun o => if weight g F o=2 ∧ weight g (support F c.paths R) o=0 then 1 else 0) :=
  Era.profile_away ..

omit [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem span_dot (c : Scene g P F h Y T) (R : Finset D) (i : Mask D) (f : SlotType → ℚ) :
    total (timesOf g T i) (fun o => f (column c R o.2))=Dues.dot (span c R i) f :=
  Era.profile_sum (g:=g) (F:=F) (H:=support F c.paths R) (T:=T) (i:=i) f

omit [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem alter_ok (hv : alter c R s full i=true) : full=true ∧ flexible g P h s i :=
  ⟨(Bool.and_eq_true _ _ |>.mp hv).1,
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hv).2).1⟩

omit [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem rates (c : Scene g P F h Y T) (hs : Stated g P h s) (hi : i ∈ g.labels P h)
    (hm : full=false → enter c R s i) :
    Dues.allowed (if full then alter c R s full i else true) (tariffs c R s full i) ∧
    Dues.dot (span c R i) (tariffs c R s full i)=dues c R s full i ∧
    dues c R s full i + (if full then 0 else Pricing.fraction g P h i*g.publicTime P h i) ≤
      (if alter c R s full i then reduced g P h s i else min 2 (s i))*g.publicTime P h i := by
  let y := span c R i
  let v := Pricing.fraction g P h i
  cases full
  · have hp := Dues.priority y (hm rfl).1.2 (f:=v) (hm rfl).2
    exact ⟨hp.1,hp.2.1,by
      rw [← span_time c R i]
      exact hp.2.2⟩
  have hp := Dues.full y (hs i hi).1 v (flex g P h s i) (fun h => (of_decide_eq_true h).2)
  refine ⟨hp.1,hp.2.1,?_⟩
  rw [←span_time c R i,ite_eq_left rfl,add_zero,ite_mul]
  exact hp.2.2

omit [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem charge_ok (c : Scene g P F h Y T) (hs : Stated g P h s)
    (hn : S ⊆ g.labels P h) (hm : ∀ i ∈ S,full=false → enter c R s i) (U : Finset V) :
    0 ≤ charge c R s full S U ∧ charge c R s full S U≤1 := by
  unfold charge
  split
  next hi =>
    have hx := (rates c hs (hn hi) (hm _ hi)).1.cap (column c R U)
    exact ⟨mul_nonneg phys_pos.le hx.1,
      (mul_le_mul_of_nonneg_left hx.2 phys_pos.le).trans (by norm_num [Cfg.phys])⟩
  exact ⟨le_rfl,zero_le_one⟩

omit [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem charge_sum (c : Scene g P F h Y T) (hs : Stated g P h s)
    (hn : S ⊆ g.labels P h) (hm : full=false → enter c R s i) (hi : i ∈ S) :
    total (timesOf g T i) (fun o => charge c R s full S o.2 / Cfg.phys)=dues c R s full i := by
  rw [←(rates c hs (hn hi) hm).2.1,←span_dot]
  apply total.eq
  intro o ho
  have hw : word g o.2=i := (mem_times.mp ho).2
  rw [charge,hw,ite_eq_left hi,mul_div_cancel_left₀ _ phys_pos.ne']

end
end R65.Supply.Pins
