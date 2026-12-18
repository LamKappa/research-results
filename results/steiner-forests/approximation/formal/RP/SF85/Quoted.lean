import RP.SF85.LedgerMean
namespace R85.Parcel
open Finset Port
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [DecidableEq E] {g : Net V E D} {P F : Finset E} {h : History E}
  {A : Finset D} {H S T B L : Finset (Mask D)} {i j : Mask D} {d : D}
  {f : Mask D → Pouch D} {n t : ℕ} {u v : Prices D} {r : ℚ}

open Sweep
open Tickets (Page)
variable [QCode V] [QCode D] [Fintype E]
  {m : Setup} {s : Prices D} {hp : (g.labels P h).Nonempty} {x : Bid E D} {τ : ℚ}
  {j₀ : ℕ} {z : Page (Mask D) D} {b : ListOf D}


def viewed (g : Net V E D) (P : Finset E) (h : History E) (s : Prices D) (b : ListOf D) :=
  Rates.NamedPool.sheet g P h b.enabled (fun i => (b.packet i).items) s

def rate (g : Net V E D) (P : Finset E) (h : History E) (s : Prices D) (b : ListOf D)
    (i : Mask D) := ((viewed g P h s b).answer i).v

def across (g : Net V E D) (P : Finset E) (h : History E) (d : D) (a : ListOf D → ℚ) :=
  average (List.range visits) (fun j => average (sheets g P h (indexAt j)) fun z =>
     a (realList g P h j d z))

def direction (g : Net V E D) (P : Finset E) (h : History E) (d : D) (s : Prices D)
    (i : Mask D) := across g P h d (fun b => rate g P h s b i)

def output (g : Net V E D) (P : Finset E) (h : History E) (m : Setup) (d : D)
    (τ : ℚ) : Workshop E D :=
  ⟨fun s => winners g P h m d s τ, direction g P h d⟩

omit [QCode V] [Fintype E] [DecidableEq D] in
theorem sheets_nonempty (hh : g.Progress P g.cost h) (j : ℕ) :
    0 < (sheets g P h (indexAt j)).length := by
  rw [sheets_eq]
  exact (Badge.submitted hh Sweep.positive (lt_of_lt_of_le (by decide : 0<2) (index_low j))).1

omit [QCode V] in
theorem weight (hh : g.Progress P g.cost h)
    (hs : ∀ i ∈ g.labels P h,0≤s i ∧ s i ≤ J)
    (d : D) (hi : i ∈ g.labels P h) :
    0≤direction g P h d s i ∧ direction g P h d s i ≤ 1 := by
  have hv (j : ℕ) (hj : j ∈ List.range visits) (z) (hz : z ∈ sheets g P h (indexAt j)) :
      0 ≤ rate g P h s (realList g P h j d z) i ∧ rate g P h s (realList g P h j d z) i ≤ 1 := by
    have h' := (actual_list hh (List.mem_range.mp hj) d hz).1
    have hw : (viewed g P h s (realList g P h j d z)).Sound :=
      Rates.NamedPool.ready hh h'.listed hs
    have h0 := (hw.answer hi).1.1
    exact ⟨h0.1,h0.2.1⟩
  have he : 0 < (List.range visits).length := by rw [List.length_range];exact Sweep.positive
  unfold direction across
  constructor
  · apply average_low he
    intro j hj
    exact average_low (sheets_nonempty hh j) fun z hz => (hv j hj z hz).1
  apply average_high he
  intro j hj
  exact average_high (sheets_nonempty hh j) fun z hz => (hv j hj z hz).2

omit [QCode V] in
theorem combine (g : Net V E D) (P : Finset E) (h : History E) (d : D) (s w : Prices D) :
    g.Account P h w s (direction g P h d s) =
    across g P h d (fun b => g.Account P h w s (rate g P h s b)) := by
  unfold Net.Account direction across
  rw [average_bill]
  congr 1
  funext j
  rw [average_bill]

variable [Nonempty D]

def first (D : Type) [Fintype D] [QCode D] [Nonempty D] :=
  (univ : Finset D).serial.head (by
    intro he
    have hs := serial_eq_nil.mp he
    obtain ⟨j,hj⟩ := (univ_nonempty : (univ : Finset D).Nonempty)
    rw [hs] at hj; contradiction)

def Pointwise (g : Net V E D) (P : Finset E) (h : History E)
    (hp : (g.labels P h).Nonempty) (m : Setup) : Prop :=
  ∀ F,g.Minimal P F → ∀ A q K L,g.Groups P h A q (Net.realIds V (P ∪ F)) K L →
    ∃ s l,g.Routing P F s ∧ ∀ v,Rates.pricesOK (g.counter P h hp) v →
      Rejection g P h m (first D) v (g.counter P h hp).tol →
      across g P h (first D) (fun b =>
        g.Account P h (g.travel P F h periods s l) v (rate g P h v b)) ≤
          Net.burden (g.volume h P) (g.bill F) L
theorem applies (hh : g.Progress P g.cost h) (hp : (g.labels P h).Nonempty) (m : Setup)
    (hx : Pointwise g P h hp m) :
    g.Compares P h hp (output g P h m (first D) (g.counter P h hp).tol) := by
  constructor
  · intro desk t _ a he
    simp only [output] at he
    exact sells_at (m:=m) (d:=first D) (s:=t) (a:=a) hh hp he
  intro desk F hf A q K L hL
  obtain ⟨s,l,hs,hb⟩ := hx _ hf _ _ _ _ hL
  refine ⟨s,l,hs,?_⟩
  intro v hv hn
  simp only [output] at hn ⊢
  refine ⟨fun i hi => weight (s:=v) (i:=i) hh hv (first D) hi,?_⟩
  rw [combine]
  exact hb v hv (failed (m:=m) (d:=first D) (s:=v) hh hp hv hn)

end
end R85.Parcel
