import BOne.LocalLayer

/-! The stored site key is the exact active prefix. Extend it by zero
to the common layout. Removing the padding and then checking the full
key prevents inactive positions from receiving any weight. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8700
set_option synthInstance.maxSize 10000
namespace BOne.Window
open Word3 Word3.Rank.Packed BOne.Size
variable {κ p m k w U : ℕ} [hp : Fact p.Prime] {T : Setup.Rig κ p m k}

def crop (p : ℕ) {a b : ℕ} (h : a ≤ b) (x : Rank.Dig p b) : Rank.Dig p a :=
  fun i => x ⟨i.val,i.isLt.trans_le h⟩
theorem crop_pad {p a b : ℕ} (h : a ≤ b) (x : Rank.Dig p a) :
    crop p h (Preview.pad p h x) = x := by
  funext i
  simp [crop,Preview.pad,i.isLt]

namespace Page
open Side
variable (r : Page T w U)
abbrev G := GridHigh p m r.depth
abbrev E := GridSite p m r.depth
abbrev F := GridFront p m r.depth
abbrev C := GridTail p m r.depth
abbrev Place := Site r.G r.E
def maps : Preview.Link p m r.depth r.a (r.b+r.c) where
  hi := (Seven.flatten p _ _).symm.toAddMonoidHom.comp (Preview.pad p r.high)
  lo := (Seven.flatten p _ _).symm.toAddMonoidHom.comp
    ((Preview.pad p r.middle).comp (Size.mainPart p r.b r.c))
  tint := (paintAxis p m r.depth).toAddMonoidHom.comp
    ((Preview.pad p r.tail).comp (Size.lastPart p r.b r.c))
  hi_inj := (Seven.flatten p _ _).symm.injective.comp (Preview.pad_inj r.high)
  inj := by
    intro x y e h
    apply separated (l:=r.b) (t:=r.c)
    · exact Preview.pad_inj r.middle ((Seven.flatten p (Seven.siteBits*m) r.depth).symm.injective e)
    · exact Preview.pad_inj r.tail ((paintAxis p m r.depth).injective h)

def full (i : r.Key) : r.Place :=
  ((Seven.flatten p _ _).symm (Preview.pad p r.high i.1),
    (Seven.flatten p _ _).symm (Preview.pad p r.middle i.2))

def decode (u : r.Place) : r.Key :=
  (crop p r.high (Seven.flatten p _ _ u.1),crop p r.middle (Seven.flatten p _ _ u.2))

theorem project (i : r.Key) : r.decode (r.full i) = i := by
  apply Prod.ext
  · exact (congrArg (crop p r.high)
      ((Seven.flatten p (Seven.highBits*m) r.x.s).apply_symm_apply (Preview.pad p r.high i.1))).trans
      (crop_pad r.high i.1)
  · exact (congrArg (crop p r.middle)
      ((Seven.flatten p (Seven.siteBits*m) r.x.s).apply_symm_apply (Preview.pad p r.middle i.2))).trans
      (crop_pad r.middle i.2)

theorem inj : Function.Injective r.full := Function.LeftInverse.injective r.project

def tint (j : ℕ) : r.F × r.C :=
  paintAxis p m r.depth (Preview.pad p r.tail (unpack p r.c j))

def loc (s : Side) (x : ℤ) : r.Place := r.maps.loc (r.P.full (s.vector r.D x))
def ink (s : Side) (x : ℤ) : r.F × r.C := r.maps.tint (r.P.low (s.vector r.D x))

theorem padded (s : Side) (x : ℤ) : r.loc s x = r.full (s.coordinate r x) := rfl
theorem exact_tint (s : Side) (x : ℤ) : r.tint (s.paintOf r x) = r.ink s x := by
  rw [tint,paintOf,unpack_pack]
  rfl

open scoped Classical
def row (s : Side) (i : ℕ) (z : r.Place) : (r.F × r.C) × ℤ :=
  let u := r.decode z
  let a := s.lookup r u i
  (r.tint a.1, if r.full u = z then a.2 else 0)

theorem on_site (s : Side) (i : ℕ) (a : r.Key) :
    r.row s i (r.full a) = (r.tint (s.lookup r a i).1,(s.lookup r a i).2) := by
  simp only [row,project,ite_true]

theorem target (x : ℤ) (h : x ∈ r.D.target) :
    (r.row dst (r.dest x) (r.loc dst x)).1 = r.ink dst x := by
  rw [padded,on_site]
  exact (congrArg r.tint (r.dest_eq x h).2).trans (r.exact_tint _ _)

theorem total (s : Side) (z : r.Place) (f : r.F × r.C → ℤ) :
    ∑ i ∈ Finset.range (p^Size.order), (r.row s i z).2 * f (r.row s i z).1 =
      ∑ x ∈ s.keysOf r.D, if r.loc s x = z then s.massAt r x * f (r.ink s x) else 0 := by
  by_cases hz : r.full (r.decode z) = z
  · obtain ⟨a,rfl⟩ : ∃ a, r.full a = z := ⟨_,hz⟩
    simp only [on_site]
    apply (s.aggregate r a (fun v => f (r.tint v))).trans
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [padded,r.inj.eq_iff,exact_tint]
  · have h (x : ℤ) : r.loc s x ≠ z := by
      intro e
      apply hz
      rw [←e,padded,project]
    simp [row,hz,h]

end Page
end BOne.Window
