import RP.SF167.VoucherInvoice
import RP.SF167.Dockets
/-! Exact copies of the ordinary records indexed by the actual clock.
This index allows the receipts to depend on a period and a block. -/
namespace R67.Era
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D}


abbrev Occ (V E : Type) := Σ _ : Era V E, Finset V
def recordOf (b : Occ V E) := b.1.stamp b.2
def book (g : Net V E D) (T : Finset (Era V E)) :=
  T.sigma fun r => g.active r.old

omit [Fintype D] in
theorem at_book {b : Occ V E} : b ∈ book g T ↔ b.1 ∈ T ∧ b.2 ∈ g.active b.1.old :=
  mem_sigma

omit [Fintype D] in
theorem posted (g : Net V E D) (T : Finset (Era V E)) (f : Era V E → Finset V → ℚ) :
    (∑ b ∈ book g T, f b.1 b.2*(recordOf b).len) = sumOver g T f := by
  rw [book,sum_sigma]
  rfl

variable (hc : ActualClock g P F h Y T)
include hc
omit [Fintype D] in
theorem book_eq (f : Stamp V → ℚ) :
    (∑ b ∈ book g T,f (recordOf b)) =
      ∑ i, f ((g.records h P 0).get i) := by
  rw [book,sum_sigma,Net.sum_get,hc.account]
  rfl

theorem read_time (i : Mask D) :
    g.exposure recordOf (book g T) i = g.publicTime P h i := by
  simpa only [Net.publicTime,Net.exposure,fiber,Net.word,←sum_filter] using!
    book_eq hc (fun b => if g.sig b.cut = i then b.len else 0)

omit [Fintype D] in
theorem read_names (hh : g.Progress P g.cost h) (d : D) :
    timeOn (book g T) (g.word recordOf) (Net.duration recordOf) d =
      2*g.death P h d := by
  have he : timeOn (book g T) (g.word recordOf) (Net.duration recordOf) d =
      timeOn univ (g.word (g.records h P 0).get) (Net.duration (g.records h P 0).get) d := by
    simpa only [timeOn,Net.duration,Net.word,←sum_filter] using!
      book_eq hc (fun b => if g.sig b.cut d ≠ 0 then b.len else 0)
  exact he.trans (Net.cumulative hh d)

omit [Fintype D] in
theorem funded (hh : g.Progress P g.cost h) : g.Funded P recordOf (book g T) := by
  have he (b) (hb : b ∈ book g T) : recordOf b ∈ g.records h P 0 :=
    recorded hc (at_book.mp hb).1 (at_book.mp hb).2
  refine ⟨fun b hb => (g.record_active hh 0 _ (he b hb)).1,
    fun b hb => (g.record_active hh 0 _ (he b hb)).2.1,?_⟩
  intro e
  exact (book_eq hc (fun b => g.charge b e)).trans_le ((g.ledger_funded hh).price e)

theorem listed {b : Occ V E} (hb : b ∈ book g T) : g.word recordOf b ∈ g.labels P h :=
  appears_public hc (at_book.mp hb).1 (at_book.mp hb).2

def Latest (g : Net V E D) (P : Finset E) (h : History E) (key : Mask D → D) :=
  ∀ j, j ≠ 0 → j (key j) ≠ 0 ∧ g.lastVisit P h j=g.death P h (key j)

theorem latest [Nonempty D] (hh : g.Progress P g.cost h) :
    ∃ key, Latest g P h key := by
  obtain ⟨key,hk⟩ := best_key (book g T) (g.word recordOf) (Net.duration recordOf)
  refine ⟨key,fun j hj => ⟨(hk _ hj).1,le_antisymm ?_ (Net.after_user (hk _ hj).1)⟩⟩
  have h₀ : (Net.activeD j).Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _, (hk _ hj).1⟩⟩
  dsimp only [Net.lastVisit]
  split
  next he =>
    apply Finset.max'_le
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    have ht := (hk _ hj).2 d (mem_filter.mp hd).2
    rw [read_names hc hh,read_names hc hh] at ht
    linarith only [ht]
  next he => exact (he (h₀.image _)).elim

theorem peak (hh : g.Progress P g.cost h) {key : Mask D → D} (hk : Latest g P h key) :
    ∀ j, j ≠ 0 → j (key j) ≠ 0 ∧ ∀ d, j d ≠ 0 →
      timeOn (book g T) (g.word recordOf) (Net.duration recordOf) d ≤
      timeOn (book g T) (g.word recordOf) (Net.duration recordOf) (key j) := by
  refine fun j hj => ⟨(hk _ hj).1,fun d hd => ?_⟩
  rw [read_names hc hh,read_names hc hh,←(hk _ hj).2]
  exact mul_le_mul_of_nonneg_left (Net.after_user hd) (by norm_num)

end
end R67.Era
