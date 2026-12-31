import RP.SF165.Supply.Bias.Physical

/-! Opening the receipt on the ordinary clock, before averaging.
Every width above two is subtracted exactly once on its own basic row. -/
namespace R65.Supply.Bias
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open scoped Classical

open R67.Era (word Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub finalMask)
open R67.Era.Season (Scene timely)
open R67.Era.Season.Scene.Brief (otherBasic nonSingle singleTime more two_parts mixed)
open R67.Guard (clip clip_eq)
open Ledger (Round Registers stage special)
open Rebate (Hold Fav)

variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    {g : Net V E D} {P F : Finset E} {R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {J K : Finset V} {o : Occ V E} {d : D}
    {i j H : Mask D} {I B S : Finset (Mask D)}
    {s₀ : Mask D → ℚ} {τ : ℚ} {L : ListOf D}
    [prec₀ : R67.Era.Season.Precision] {a : Scene g P F h Y T}
    {z : Mask D → Rate.Action} {Z : Finset (TrialID V E)}
    {b : Finset V → Stop.Crown V} {key : Mask D → D}


open Pins.Measurement (core uses)
open Rate.Graph (oneBit_bounds)
variable {f : Read D} {d₀ : D}

def payoff (g : Net V E D) (F : Finset E) (T : Finset (Era V E))
    (i : Mask D) (x : ℚ) :=
  (1-x)*singleTime g F T i + x*nonSingle g F T i - more g F T i

def earned (a : Scene g P F h Y T) (J : Finset V) (f : Read D) (i : Mask D) :=
  payoff g F T i (oneBit (wanted a J f i))-expense a J f i

def extra (a : Scene g P F h Y T) (J : Finset V) (f : Read D) :=
  total (book g T) fun o => shared a J o (f (letter g o))

section
omit [DecidableEq D]

omit prec₀ in
theorem payoff_eq (g : Net V E D) (F : Finset E) (T : Finset (Era V E))
    (i : Mask D) (x : Bit) :
    total (timesOf g T i) (fun o => primary g F o x)=payoff g F T i (oneBit x) := by
  rw [payoff,singleTime,nonSingle,more,←total.scale,←total.scale,←total.add,←total.sub]
  apply total.eq
  intro o _
  unfold primary result
  split <;> ring

theorem pieces (a : Scene g P F h Y T) (J : Finset V) (f : Read D) (o : Occ V E) :
    bill a J (wanted a J f) o =
      shared a J o (f (letter g o)) + (if letter g o ∈ a.pureWords J then
        primary g F o (wanted a J f (letter g o)) else 0) := by
  by_cases hi : letter g o ∈ a.pureWords J
  · have hs : ¬special a J o := fun h => no_mix h hi
    simp only [bill,bidAt,shared,ite_eq_left hi,ite_eq_right hs,zero_add]
  have hh : letter g o ∉ repairs a J :=
    fun h => hi (other.mp (original h)).2
  simp only [bill,bidAt,ite_eq_right hi,wanted,ite_eq_right hh,add_zero]

theorem split (a : Scene g P F h Y T) (J : Finset V) (f : Read D) :
    total (book g T) (bill a J (wanted a J f)) =
      extra a J f + ∑ i ∈ a.pureWords J,payoff g F T i (oneBit (wanted a J f i)) := by
  rw [total.eq (A:=book g T) (fun o _ => pieces a J f o),total.add]
  unfold extra
  congr 1
  rw [total.split a.clock]
  have hx : (g.labels P h).filter (fun i => i ∈ a.pureWords J)=a.pureWords J := by
    ext i
    exact mem_filter.trans ⟨And.right,fun h => ⟨basic_label h,h⟩⟩
  conv_rhs => rw [←hx,sum_filter]
  apply sum_congr rfl
  intro i _
  split
  next hi =>
    rw [←payoff_eq]
    exact total.eq fun o ho => by rw [(mem_times.mp ho).2,ite_eq_left hi]
  next hi =>
    apply sum_eq_zero
    intro o ho
    dsimp only
    rw [(mem_times.mp ho).2,ite_eq_right hi,zero_mul]

theorem head_pay (a : Scene g P F h Y T) (hf : f (finalMask g P F T J)=1) :
    let H := finalMask g P F T J
    payoff g F T H (oneBit (wanted a J f H))=nonSingle g F T H-more g F T H := by
  have hn : finalMask g P F T J ∉ repairs a J := fun h => (other.mp (original h)).1 rfl
  simp [payoff,wanted,hn,hf,oneBit]

theorem value (a : Scene g P F h Y T) (hj : Hold g P F h T J)
    (hf : f (finalMask g P F T J)=1) :
    let H := finalMask g P F T J
    total (book g T) (bill a J (wanted a J f)) - (∑ i ∈ otherBasic a J,expense a J f i) =
      nonSingle g F T H-more g F T H+(∑ i ∈ otherBasic a J,earned a J f i)+extra a J f := by
  dsimp only
  rw [split,←add_sum_erase _ _ (basic_head a hj),head_pay a hf]
  unfold earned otherBasic
  rw [sum_sub_distrib]
  ring

end

variable [Fintype E] [Nonempty V] [QCode V] [QCode E] [QCode D]
theorem cleared (M : Round a Z b key L s₀ τ z) (N : Registers a)
    (hj : Hold g P F h T J) (hp : Fav g P F h T J)
    (hs : uses (N.names J) f) (hf : f (finalMask g P F T J)=1) :
    let H := finalMask g P F T J
    s₀ H*g.publicTime P h H + nonSingle g F T H - more g F T H +
      (∑ i ∈ otherBasic a J,earned a J f i)+extra a J f ≤
      Period.limitPrice a J (N.names J) s₀ L τ z := by
  have he := certified M N hj hp hs hf
  dsimp only at he ⊢
  rw [value a hj hf] at he
  linarith only [he]

end
end R65.Supply.Bias
