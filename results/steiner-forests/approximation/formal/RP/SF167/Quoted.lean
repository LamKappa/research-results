import RP.SF167.LedgerMean
import RP.SF167.TwoLevels
import RP.SF167.RankComparison
namespace R67.Parcel
noncomputable section
open Finset Sweep Port
open scoped Classical
variable {V E D : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [DecidableEq E] {g : Net V E D} {P F : Finset E} {h : History E}
  {i : Mask D} {b : ListOf D} {d : D}

def showList (hl : Law g P h b) : Pricing.Display g P h where
  eligible := b.enabled
  names i := (b.packet i).items
  first i := b.packet i center
  valid _ hi := hl.listed hi
  member i _ := Pouch.has _ _
  supported i hi _ hd := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp hd
    exact hl.marks i hi k

variable [QCode D]
omit [DecidableEq D] in
theorem sheets_nonempty (hh : g.Progress P g.cost h) (j : ℕ) :
    0 < (sheets g P h (indexAt j)).length := by
  rw [sheets_eq]
  exact (Badge.submitted hh Sweep.positive (lt_of_lt_of_le (by decide : 0<2) (index_low j))).1

variable [Fintype E]
def spread (hh : g.Progress P g.cost h) (d : D) : Pricing.Levels g P h where
  outer := visits
  pos := Sweep.positive
  inner j := (sheets g P h (indexAt j.val)).length
  full j := sheets_nonempty hh j.val
  offer j t := showList (actual_list hh j.isLt d ((sheets g P h (indexAt j.val)).get_mem t)).1

def across (g : Net V E D) (P : Finset E) (h : History E) (d : D) (a : ListOf D → ℚ) :=
  average (List.range visits) (fun j => average (sheets g P h (indexAt j)) fun z =>
    a (realList g P h j d z))

variable (hh : g.Progress P g.cost h) (d : D)

def contents (x : (spread hh d).Idx) :=
  realList g P h x.1.val d ((sheets g P h (indexAt x.1.val)).get x.2)

def averageLevel {A : Type} (B : Pricing.Levels g P h) (f : B.Idx → A) (w : A → ℚ) :=
  B.panel.mean (fun j => w (f (B.slot j)))
theorem avg_range (n : ℕ) (a : ℕ → ℚ) :
    average (List.range n) a = (∑ j : Fin n, a j.val) / n := by
  unfold average
  apply congrArg₂ (· / ·)
  · apply Fintype.sum_equiv (finCongr List.length_range)
    intro j
    simp only [List.get_eq_getElem,List.getElem_range]
    rfl
  rw [List.length_range]

theorem agrees (a : ListOf D → ℚ) :
    averageLevel (spread hh d) (contents hh d) a = across g P h d a := by
  unfold averageLevel
  rw [Pricing.Levels.mean_eq (spread hh d) (fun x => a (contents hh d x)),across,avg_range]
  rfl

variable [QCode V] [QCode E] {m : Setup}
    {s : Prices D} {hp : (g.labels P h).Nonempty}

def dualTest (g : Net V E D) (P : Finset E) (h : History E)
    (hp : (g.labels P h).Nonempty) (m : Setup) (d : D) (s : Prices D) :=
  match Pricing.rankSearch g P h hp s with
  | some b => some b
  | none => winners g P h m d s (Pricing.desk g P h hp).tol

include hh in
theorem success {t : Pricing.Order E D}
    (h₁ : dualTest g P h hp m d ((Pricing.desk g P h hp).shown s) = some t) :
    (Pricing.desk g P h hp).used s t ∧ Pricing.accepted g P h t := by
  unfold dualTest at h₁
  split at h₁
  next a he =>
    cases h₁
    exact Pricing.rank_hit he
  exact sells_at hh hp h₁

include hh in
theorem rejected (hs : Pricing.announced g P h s)
    (he : dualTest g P h hp m d s = none) :
    Pricing.rankSearch g P h hp s = none ∧
    Rejection g P h m d s (Pricing.desk g P h hp).tol := by
  unfold dualTest at he
  split at he
  · contradiction
  next ht => exact ⟨ht,failed hh hp hs he⟩

def first (D : Type) [Fintype D] [QCode D] [Nonempty D] :=
  (univ : Finset D).serial.head (by
    intro he
    have hs := serial_eq_nil.mp he
    obtain ⟨j,hj⟩ := (univ_nonempty : (univ : Finset D).Nonempty)
    rw [hs] at hj; contradiction)


end
end R67.Parcel
