import RP.SF165.Supply.RowSupport

/-! Row and owner sums for the three actual public branches. The list
choice is made before seeing the final selected set. -/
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

open R67.Era (count parent_part)
open R67.Era.Season.Scene.Brief (young waiting slack stranded foreign not_late pure_lost)

variable {a : Batch g P F h Y T s b full H}

def plain (c : Scene g P F h Y T) (J : Finset V) (R : Finset D) (s : Mask D → ℚ)
    (b : ListOf D) (take : Mask D → Prop) (i : Mask D) :=
  if i ∈ b.enabled ∧ take i then fullDues c R s i
  else if ∀ j ∈ young c J,j ∈ b.enabled → take j → ∀ k,i (b.packet j k)=0 then
    (span c R i).single else 0

def listed (c : Scene g P F h Y T) (J : Finset V) (R : Finset D) (s : Mask D → ℚ)
    (b : ListOf D) (take : Mask D → Prop) :=
  ∑ i ∈ young c J,plain c J R s b take i

def singlesDue (c : Scene g P F h Y T) (J : Finset V) (R : Finset D) :=
  slack c J + ∑ i ∈ young c J,(span c R i).single

def doubleDue (c : Scene g P F h Y T) (J : Finset V) (R : Finset D) :=
  ∑ i ∈ young c J,2*(span c R i).other

def live (g : Net V E D) (P : Finset E) (h : History E)
    (s : Mask D → ℚ) (b : ListOf D) (i : Mask D) :=
  i ∈ b.enabled ∧ flexible g P h s i

def liftIf (c : Scene g P F h Y T) (R : Finset D) (s : Mask D → ℚ)
    (b : ListOf D) (i : Mask D) :=
  if live g P h s b i then G c R s i else 0

def raised (c : Scene g P F h Y T) (J : Finset V) (R : Finset D)
    (s : Mask D → ℚ) (b : ListOf D) :=
  ∑ i ∈ young c J,liftIf c R s b i

def firstDue (c : Scene g P F h Y T) (J : Finset V) (R : Finset D)
    (s : Mask D → ℚ) (b : ListOf D) (go : Bool) :=
  singlesDue c J R + if go then raised c J R s b else doubleDue c J R

def gross (g : Net V E D) (P : Finset E) (h : History E) (s : Mask D → ℚ)
    (B : Finset (Mask D)) := ∑ i ∈ B,s i*g.publicTime P h i

def expense (c : Scene g P F h Y T) (J : Finset V) (τ : ℚ) (x : ℚ) (n : ℕ) :=
  (1+2*Cfg.ε/Cfg.phys)*g.bill (tree g P F J) + x*Era.charge g P F T J (c.cap J) +
    n*τ/Cfg.phys

def capital (c : Scene g P F h Y T) (J : Finset V) (τ : ℚ) :=
  expense c J τ 100 (young c J).card

namespace Credit
variable {p : a.State} (u : Credit c J R a p I)
include u

theorem plain_row (hf : full=true)
    (take : Mask D → Prop) (hi : i ∈ young c J)
    (he : ∀ j,j ∈ a.entries ↔ j ∈ young c J ∧ j ∈ b.enabled ∧ take j ∧
      silentOn R j ∧ silentOn H j) :
    plain c J R s b take i ≤ u.amount i := by
  unfold plain
  split
  next hx =>
    exact u.full_row hf hi fun hr hh => (he i).mpr ⟨hi,hx.1,hx.2,hr,hh⟩
  split
  next hv =>
    apply u.protected_single (mem_filter.mp hi).2
    intro j hj k
    obtain ⟨h₀,h₁,h₂,_⟩ := (he j).mp hj
    exact hv j h₀ h₁ h₂ k
  exact u.amount_nn _

theorem all_rows (hf : full=true) (take : Mask D → Prop)
    (he : ∀ j,j ∈ a.entries ↔ j ∈ young c J ∧ j ∈ b.enabled ∧ take j ∧
      silentOn R j ∧ silentOn H j) :
    listed c J R s b take ≤
      a.income p I + total (book g T) (extra c J R H) := by
  have hv := u.ledger (fun _ => 0) (plain c J R s b take)
    (fun _ _ _ => rfl) (fun _ _ => Nat.cast_nonneg _) (fun _ hi => u.plain_row hf take hi he)
  simpa [listed,total,hf] using hv

theorem priority_rows (hf : full=false)
    (act : ListOf D) (he : ∀ i ∈ young c J,live g P h s act i →
      0 < G c R s i → silentOn R i → silentOn H i → i ∈ a.entries) :
    singlesDue c J R + raised c J R s act ≤
      a.income p I + total (book g T) (extra c J R H) := by
  have hv := u.ledger (fun _ => 0) (fun i => (span c R i).single+liftIf c R s act i)
    (fun _ _ _ => rfl) (fun _ _ => Nat.cast_nonneg _)
    (fun i hi => u.priority hf hi (live g P h s act i) And.right (he i hi))
  simpa [singlesDue,raised,hf,total,sum_add_distrib,add_assoc] using hv

theorem resting_rows (hf : full=false) (hn : I=∅)
    (h : a.realUse p I ⊆ support F c.paths R) :
    singlesDue c J R + doubleDue c J R ≤
      a.income p I + total (book g T) (extra c J R H) := by
  have hv := u.ledger (fun _ => 0) (fun i => (span c R i).single+2*(span c R i).other)
    (fun _ _ _ => rfl) (fun _ _ => Nat.cast_nonneg _)
    (fun _ hi => u.resting hf (mem_filter.mp hi).2 (by simp [hn]) h)
  simpa [singlesDue,doubleDue,hf,total,sum_add_distrib,add_assoc] using hv

end Credit

namespace Plan
variable (q : Plan g P h s b full H A W L Y₀ S α z₀)
include q
omit q₀ in
theorem roots_only (hc : ActualClock g P F h Y T) (p : (q.pack hc).State) (hn : I=∅) :
    (q.pack hc).realUse p I ⊆ L := by
  subst I
  intro e he
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  obtain ⟨t,ht,hu⟩ := mem_biUnion.mp (mem_toLeft.mp he)
  rcases (q.pack hc).either_task p (empty_subset _) ht with hroot|⟨j,hj,_⟩
  · exact (mem_union.mp (paid_mem.mp ((q.root hroot).1 hu))).resolve_left hn
  exact (notMem_empty j hj).elim

end Plan
end
end R65.Supply.Pins
