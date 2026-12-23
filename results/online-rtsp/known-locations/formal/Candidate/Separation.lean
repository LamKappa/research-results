import Candidate.Conic
namespace OnlineRTSP.Deterministic

/-- Four old, four live and four reserve prices on the same actual history. -/
structure Cash where
  old : Point
  live : Point
  reserve : Point

def Cash.each (p : Cash) (pred : Rat → Prop) :=
  (∀ i, pred (p.old i)) ∧ (∀ i, pred (p.live i)) ∧ (∀ i, pred (p.reserve i))

def Cash.amount (p : Cash) := total p.old + total p.live + total p.reserve
def Cash.pair (b p : Cash) := dot b.old p.old + dot b.live p.live + dot b.reserve p.reserve

theorem Cash.bound {p b : Cash} {Z : Rat}
    (n : p.each (0 ≤ ·)) (u : b.each (· ≤ Z)) : b.pair p ≤ Z*p.amount := by
  have one (f g : Point) (nn : ∀ i, 0 ≤ g i) (h : ∀ i, f i ≤ Z) : dot f g ≤ Z*total g := by
    have x := dot_mono (w:=fun _ => Z) nn h
    unfold total dot at *
    grind
  obtain ⟨a,c,e⟩ := n
  obtain ⟨aa,cc,ee⟩ := u
  have x := one _ _ a aa
  have y := one _ _ c cc
  have z := one _ _ e ee
  unfold pair amount;grind

structure Bill where
  form : Form
  prices : Cash

def Bill.due (b : Bill) (s : Status) (p : Cash) := b.form.value s + b.prices.pair p

def Bill.empty : Bill :=
  let o : Point := fun _ => 0
  ⟨⟨0,0,0,0,o,o,o⟩,⟨o,o,o⟩⟩

def Bill.combine (t : Rat) (a b : Bill) : Bill :=
  let h := fun u v : Rat => t*u+v
  let join := fun p q : Point => fun i => h (p i) (q i)
  let f := a.form
  let g := b.form
  ⟨⟨h f.offset g.offset,h f.px g.px,h f.py g.py,h f.clock g.clock,
    join f.axis g.axis,join f.debit g.debit,join f.mass g.mass⟩,
   ⟨join a.prices.old b.prices.old,join a.prices.live b.prices.live,
    join a.prices.reserve b.prices.reserve⟩⟩

theorem Bill.empty_due (s : Status) (p : Cash) : empty.due s p = 0 := by
  simp only [empty,due,Form.value,Cash.pair,dot]
  grind

theorem Bill.combine_due (s : Status) (p : Cash) (t : Rat) (a b : Bill) :
    (combine t a b).due s p = t*a.due s p + b.due s p := by
  have d (u v w : Point) :
      dot (fun i => t*u i+v i) w = t*dot u w + dot v w := by unfold dot;grind
  simp only [combine,due,Form.value,Cash.pair,d]
  grind

def Bill.separates (b : Bill) (g : Area) (Z : Rat) :=
  0 ≤ Z ∧ b.prices.each (· ≤ Z) ∧ b.form.directions g Z ∧
  ∀ v, g.finite v → b.form.value v + 9*Z < 0

theorem Bill.negative {g : Area} (ok : g.Proper) {s : Status} (p : g.admits s)
    {c : Cash} (n : c.each (0 ≤ ·)) (cap : s.rent + c.amount ≤ 9)
    {b : Bill} {Z : Rat} (h : b.separates g Z) : b.due s c < 0 := by
  obtain ⟨pos,prices,d,finite⟩ := h
  obtain ⟨v,ve,e⟩ := Area.control ok p pos d
  have a := finite v ve
  have r := Cash.bound n prices
  have t := Rat.mul_le_mul_of_nonneg_left cap pos
  unfold due;grind

/-- One term can be the maximum of many forms. A sum of two maxima can
    use both choices. The joint bill includes each price vector only once. -/
structure Term where
  weight : Rat
  allowed : Bill → Prop

def Term.fails (s : Status) (c : Cash) (row : Term) :=
  ∃ b, row.allowed b ∧ 0 ≤ b.due s c

inductive Weighted : List Term → Bill → Prop where
  | nil : Weighted [] .empty
  | cons {row : Term} {tail : List Term} {u v : Bill}
      (ok : row.allowed u) (rest : Weighted tail v) :
      Weighted (row::tail) (.combine row.weight u v)

theorem combine_failures {s : Status} {p : Cash} {xs : List Term}
    (pos : ∀ x ∈ xs, 0 ≤ x.weight) (fail : ∀ x ∈ xs, x.fails s p) :
    ∃ b, Weighted xs b ∧ 0 ≤ b.due s p := by
  induction xs with
  | nil => exact ⟨_,.nil,by rw [Bill.empty_due];exact Rat.le_refl⟩
  | cons a l ih =>
    obtain ⟨u,e,f⟩ := fail a (.head _)
    obtain ⟨v,w,d⟩ := ih (fun x m => pos x (.tail _ m)) (fun x m => fail x (.tail _ m))
    refine ⟨_,.cons e w,?_⟩
    rw [Bill.combine_due]
    have h := Rat.mul_nonneg (pos a (.head _)) f
    grind

/-- General certificate implication. In an implementation one may prove
    finite dominance using maxima over all row choices at each corner/ray. -/
theorem not_all_fail {g : Area} (ok : g.Proper) {s : Status} (p : g.admits s)
    {c : Cash} (n : c.each (0 ≤ ·)) (cap : s.rent + c.amount ≤ 9)
    {xs : List Term} (pos : ∀ x ∈ xs, 0 ≤ x.weight)
    (test : ∀ b, Weighted xs b → ∃ Z, b.separates g Z) :
    ∃ x ∈ xs, ¬ x.fails s c := by
  apply Classical.byContradiction
  intro h
  have all : ∀ x ∈ xs, x.fails s c := by
    intro x m
    exact Classical.byContradiction (fun no => h ⟨x,m,no⟩)
  obtain ⟨b,w,u⟩ := combine_failures pos all
  obtain ⟨Z,z⟩ := test b w
  have t := Bill.negative ok p n cap z
  grind

end OnlineRTSP.Deterministic
