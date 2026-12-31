import RP.SF165.Supply.Roster

/-! Equal weights between levels and then between the actual tables inside
one level. The public display and the unfilled packet representation agree. -/
namespace R65.Supply
noncomputable section
open Finset R67
open Grades
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
  [DecidableEq V] [DecidableEq E] [DecidableEq D] [QCode D]
  {g : Net V E D} {P : Finset E} {h : History E}
def spread (hh : g.Progress P g.cost h) (d : D) : Pricing.Levels g P h where
  outer := visits
  pos := Grades.positive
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
theorem agrees (a : ListOf D → ℚ) :
    averageLevel (spread hh d) (contents hh d) a = across g P h d a := by
  unfold averageLevel
  rw [Pricing.Levels.mean_eq (spread hh d) (fun x => a (contents hh d x)),across,R67.Parcel.avg_range]
  rfl


theorem contents_valid (x : (spread hh d).Idx) : Law g P h (contents hh d x) :=
  (actual_list hh x.1.isLt d ((sheets g P h (indexAt x.1.val)).get_mem x.2)).1

theorem contents_display (x : (spread hh d).Idx) :
    (spread hh d).offer x.1 x.2 = showList (contents_valid hh d x) := rfl

theorem offer_listed (x : (spread hh d).Idx) :
    ((spread hh d).offer x.1 x.2).eligible = (contents hh d x).enabled := rfl

theorem offer_packet (x : (spread hh d).Idx) (i : Mask D) :
    ((spread hh d).offer x.1 x.2).names i = ((contents hh d x).packet i).items := rfl

theorem offer_first (x : (spread hh d).Idx) (i : Mask D) :
    ((spread hh d).offer x.1 x.2).first i = (contents hh d x).packet i R65.Supply.center := rfl

end
end R65.Supply
