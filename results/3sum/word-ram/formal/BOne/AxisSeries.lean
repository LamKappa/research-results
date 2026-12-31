import BOne.LiftSites

/-! Coordinate readers for the transposed repetition convention used
by Seven.flatten, with variable active prefixes and explicit zero fill. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8300
namespace BOne.Window
open Word3 Word3.Ram
variable {X : Type} {C : Context X} {p d m : ℕ} [hp : Fact p.Prime] {s u : X → ℕ}

theorem split_series (hs : NatFast C s) {v : (x : X) → Rank.Dig p (d*s x)}
    (h : Series C v) :
    Series C (N:=s) (fun x => (Seven.flatten p d (s x)).symm (v x)) := by
  constructor
  intro Y E π e i hi
  apply Static.pi
  intro j
  exact h.get e (fun y => finProdFinEquiv (j,i y))
    (hi.add ((e.nat hs).mul (NatFast.const E j.val)))

theorem join_series (hs : NatFast C s)
    {v : (x : X) → Fin (s x) → Rank.Dig p d} (h : Series C v) :
    Series C (N:=fun x => d*s x) (fun x => Seven.flatten p d (s x) (v x)) := by
  constructor
  intro Y E π e i hi
  have last := e.nat hs
  have r := h.get e (fun y => (finProdFinEquiv.symm (i y)).2)
    (hi.mod last (fun y => Nat.zero_lt_of_lt (finProdFinEquiv.symm (i y)).2.isLt))
  have j : Static E (fun y => (finProdFinEquiv.symm (i y)).1) :=
    Static.decode Fin.val Fin.val_injective (hi.div last)
  exact (r.pair j).map (fun z => z.1 z.2)

omit hp in
theorem take_series (hu : ∀ x, u x ≤ s x) {v : (x : X) → Rank.Dig p (s x)}
    (h : Series C v) :
    Series C (N:=u) (fun x => crop p (hu x) (v x)) :=
  ⟨fun {_ _ _} e i hi => h.get e (fun y => ⟨(i y).val,(i y).isLt.trans_le (hu _)⟩) hi⟩

omit hp in
theorem zero_extend (hu : ∀ x, u x ≤ s x) (hw : NatFast C u)
    {v : (x : X) → Rank.Dig p (u x)} (h : Series C v) :
    Series C (N:=s) (fun x => Preview.pad p (hu x) (v x)) := by
  constructor
  intro Y E π e i hi f
  let P := fun y => (i y).val < u (π y)
  apply NatFast.cases (P:=P) (hi.lt (e.nat hw))
  · let j := fun y : {y // P y} => (⟨(i y.val).val,y.property⟩ : Fin (u (π y.val)))
    have a := h.get (e.chain (E.enter P)) j ((E.enter P).nat hi)
    apply (a f).change
    intro y
    have t : (i y.val).val < u (π y.val) := y.property
    simp [Preview.pad,j,t]
  · apply (NatFast.const _ (f 0)).change
    intro y
    have t : ¬(i y.val).val < u (π y.val) := y.property
    simp [Preview.pad,t]

theorem from_word (hs : Width C s) {v : X → ℕ} (hv : NatFast C v)
    (h : ∀ x, v x < p^(s x)) :
    Series C (N:=s) (fun x => Rank.Packed.unpack p (s x) (v x)) :=
  Probe.Link.projection hs (hv.change fun x => (Rank.Packed.pack_unpack (h x)).symm)

omit hp in
theorem join_two {a b l : X → ℕ} (e : ∀ x, l x = a x+b x)
    {v : (x : X) → Rank.Dig p (l x)}
    (h : Series C v) (ha : NatFast C a) :
    let z := fun x => Seven.divide p (a x) (b x) (Series.resize (e x) (v x))
    Series C (N:=a) (fun x => (z x).1) ∧ Series C (N:=b) (fun x => (z x).2) := by
  have q := h.cast e
  exact ⟨q.initial,q.remaining ha⟩

end BOne.Window
