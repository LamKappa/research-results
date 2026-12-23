import Candidate.ModelSlope
namespace OnlineRTSP.Enclose
open Listing Deterministic
variable {p X x y u v q w h a b : Rat} {t : Tile} {r s : Jet}
variable {i j : Nat} {c : Code} {l : Line}

theorem Within.markP (k : Within t p X) : Marks t p X t.P p := ⟨_,k.P⟩
theorem Within.markX (k : Within t p X) : Marks t p X t.X X := ⟨_,k.xVal⟩
theorem mz (t : Tile) (p X : Rat) : Marks t p X zero 0 := ⟨_,jz ..⟩
theorem m1 (t : Tile) (p X : Rat) : Marks t p X one 1 := ⟨_,j1 ..⟩
theorem m2 (t : Tile) (p X : Rat) : Marks t p X twice 2 := ⟨_,j2 ..⟩
theorem mh (t : Tile) (p X : Rat) : Marks t p X half (1/2) := ⟨_,jhalf ..⟩
theorem mr (t : Tile) (p X : Rat) (i : Nat) :
    Marks t p X (coeff i) (row i).price := ⟨_,jcoeff ..⟩

theorem Marks.here (a : Marks t p X r x) : r.val.good x := by
  obtain ⟨_,h⟩ := a;exact h.here
theorem Marks.pos (a : Marks t p X r x) (b : r.positive=true) : 0 < x :=
  a.here.pos (Bool.and_eq_true_iff.mp b).1
theorem Marks.range (a : Marks t p X r x) (k : Within t p X) : (t.range r).good x := by
  obtain ⟨_,h⟩ := a;exact k.bound h

theorem Marks.move (a : Marks t p X r x) (e : x=y) : Marks t p X r y := e ▸ a
theorem Marks.neg (a : Marks t p X r x) : Marks t p X r.neg (-x) := by
  obtain ⟨_,m⟩ := a;exact ⟨_,Estimate.neg m⟩
theorem Marks.sq (a : Marks t p X r x) : Marks t p X r.squared (sq x) := by
  obtain ⟨_,m⟩ := a;exact ⟨_,Estimate.square m⟩
theorem Marks.add (a : Marks t p X r x) (b : Marks t p X s y) :
    Marks t p X (r.add s) (x+y) := by
  obtain ⟨_,m⟩ := a;obtain ⟨_,n⟩ := b;exact ⟨_,Estimate.add m n⟩
theorem Marks.sub (a : Marks t p X r x) (b : Marks t p X s y) :
    Marks t p X (r.sub s) (x-y) := by
  obtain ⟨_,m⟩ := a;obtain ⟨_,n⟩ := b;exact ⟨_,Estimate.sub m n⟩
theorem Marks.mul (a : Marks t p X r x) (b : Marks t p X s y) :
    Marks t p X (r.mul s) (x*y) := by
  obtain ⟨_,m⟩ := a;obtain ⟨_,n⟩ := b;exact ⟨_,Estimate.mul m n⟩
theorem Marks.div (a : Marks t p X r x) (b : Marks t p X s y) (pos : s.positive=true) :
    Marks t p X (r.div s) (x/y) := by
  obtain ⟨_,m⟩ := a;obtain ⟨_,n⟩ := b;exact ⟨_,Estimate.div m n pos⟩
theorem Marks.minor (a : Marks t p X r x) (b : Marks t p X s y) :
    Marks t p X (r.minor s) (min x y) := by
  obtain ⟨_,m⟩ := a;obtain ⟨_,n⟩ := b;exact ⟨_,Estimate.minor m n⟩
theorem Marks.expense (a : Marks t p X r x) (b : Marks t p X s y) (i : Nat) :
    Marks t p X (expense i r s) (loss i x y) := by
  obtain ⟨_,m⟩ := a;obtain ⟨_,n⟩ := b;exact ⟨_,Estimate.loss_at m n i⟩

theorem Marks.divided (a : Marks t p X r x) (b : Marks t p X s y) (i : Nat) :
    Marks t p X (divided i r s) (grad i x y) := by
  obtain ⟨_,m⟩ := a;obtain ⟨_,n⟩ := b;exact ⟨_,Estimate.divided_at m n i⟩

theorem Marks.order (a : Marks t p X r x) (b : Marks t p X s y) (m : r.val.hi ≤ s.val.lo) :
    x ≤ y := Rat.le_trans a.here.2 (Rat.le_trans (read_mono.mpr m) b.here.1)

def Certified (i : Nat) (t : Tile) (p h X w : Rat) (c : Code) (l : Line) :=
  c.OK p X ∧ (c.value p h X w ≤ guarantee i p h X → Fails t p X w h l)

end OnlineRTSP.Enclose
