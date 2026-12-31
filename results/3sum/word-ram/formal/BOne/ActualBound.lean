import BOne.SizesToCounts
import Mathlib.Logic.Equiv.Fin.Basic

/-! Concrete digits for both menus. No externally supplied list of
queries, trial outcomes, or data-dependent advice. The identities and
the enumeration bounds here still need the implementation cost proof.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
namespace BOne.Seven
open BOne.Flag Screen Word3.Rank
open scoped Classical

def flatten (p u s : ℕ) : (Fin s → Dig p u) ≃+ Dig p (u*s) where
  toFun f z := f (finProdFinEquiv.symm z).2 (finProdFinEquiv.symm z).1
  invFun f i j := f (finProdFinEquiv (j,i))
  left_inv f := by funext i j;simp
  right_inv f := by funext z;exact congrArg f ((finProdFinEquiv (m:=u) (n:=s)).apply_symm_apply z)
  map_add' _ _ := rfl

def divide (p a b : ℕ) : Dig p (a+b) ≃+ (Dig p a × Dig p b) where
  toEquiv := (Fin.appendEquiv a b).symm
  map_add' _ _ := rfl

def append (p a b : ℕ) : (Dig p a × Dig p b) ≃+ Dig p (a+b) := (divide p a b).symm

abbrev C (p m : ℕ) := Binary.Dg p (tailBits*m)
def positionLength (m s : ℕ) := highBits*m*s + siteBits*m*s
def pointLength (m s : ℕ) := positionLength m s + colorBits*m*s + highBits*m*s

def siteDigits (p m s : ℕ) : Certificate.SiteAxis p m s ≃+ Dig p (positionLength m s) :=
  ((flatten p (highBits*m) s).prodCongr (flatten p (siteBits*m) s)).trans (append p _ _)

def pointDigits (p m s : ℕ) : Certificate.PointAxis p m s ≃+ Dig p (pointLength m s) :=
  ((((siteDigits p m s).prodCongr (flatten p (colorBits*m) s)).trans
    (append p _ _)).prodCongr (flatten p (highBits*m) s)).trans (append p _ _)

abbrev Data (p m s : ℕ) := Input (H p m) (E p m) (U p m) (Fin s → C p m) s

namespace Certificate
variable {p m J b s : ℕ} [Fact p.Prime] (B : Certificate p m J b)

def maps (D : Data p m s) := B.shifts D (siteDigits p m s) (flatten p (colorBits*m) s)
   (pointDigits p m s) (flatten p (tailBits*m) s)

/-- Four observations of the same selected pair of maps. The count
is over complete basic and tail keys including the nonzero difference,
and includes the later-rejected noncanonical suppliers. -/
def Reads (k : ℕ) (D : Data p m s)
    (P : Paint (H p m) (E p m) (U p m) (Fin s → C p m) s) : Prop :=
  let y := (chosen B.book (B.Active s) D P).card
  y ≤ volume keepBits k ∧
  y*(Fintype.card (E p m))^s ≤ volume probeBits k ∧
  (∑ d ∈ B.Active s, matchesFor B.book D P d) ≤ volume hitBits k ∧
  ∀ (z : SiteAxis p m s) (j : Fin s → H p m),
    let x := D.request P z j
    let v := D.vector P (D.field P x)
    (B.book.encoding.blocks s).names.folded B.g (b*s) v x -
      (∑ d ∈ B.Active s, Names.gain B.g (b*s) d * (B.pane d).ledger D P x) = D.raw z j

theorem reads (hp : 400000000 ≤ digits p) (hm : 0 < m) (hs : 0 < s) (D : Data p m s) :
    B.Reads (length p m*s) D (B.maps D) := by
  obtain ⟨hu,hv,hw⟩ := B.joined D (siteDigits p m s) (flatten p (colorBits*m) s)
    (pointDigits p m s) (flatten p (tailBits*m) s) hp hm hs
  exact ⟨hu,hv,hw,B.restore hs D (B.maps D)⟩

end Certificate

/-- No arm of this theorem assumes an encoding, an algorithm for
finding a low rank, or a promise on the input colours. It does not
bound the work of computing the dense layer tables or trial scores. -/
theorem for_all_tables {p J b : ℕ} [Fact p.Prime] (hp : 400000000 ≤ digits p)
    (hj : 0 < J) (hb : 0 < b) (hr : b*shiftBits = J*betaBits) :
    ∀ᶠ m : ℕ in Filter.atTop, ∃ B : Certificate p m J b,
      ∀ s : ℕ, 0 < s → ∀ D : Data p m s, B.Reads (length p m*s) D (B.maps D) := by
  filter_upwards [eventually_certified (p:=p) (le_trans (by decide) hp) hj hb hr,
    Filter.eventually_ge_atTop 1] with m hc hm
  exact ⟨hc.some,fun _ hs _ => hc.some.reads hp hm hs _⟩

end BOne.Seven
