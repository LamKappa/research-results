import BOne.TrialBounds
import BOne.TailScores
import BOne.Certificate

/-! From the local coding to actual numbers of right lookups and
fully materialized dictionary matches. The bounds are simultaneous
with the signed readout, for any tables. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8192
namespace BOne
open scoped Classical
open Screen Finset Word3.Rank BOne.Flag

namespace Seven
variable {p k n l m s : ℕ}

theorem spatial {u v h y z w : ℕ} (hk : 0 < k) (hbits : 3*(l+n) ≤ k)
    (hl : volume (tailBits-1) k ≤ p^l)
    (hn : volume (colorBits-1) k ≤ p^n) (hn' : p^n ≤ volume colorBits k)
    (hw : w ≤ volume (wordBits+1) k)
    (hu : u ≤ volume siteBits k)
    (hh : h ≤ volume (saveBits+2) k)
    (hv : v ≤ volume (viewBits+3) k)
    (hy : y * p^n ≤ 8^n*v)
    (hz : z * p^(l+2*n) ≤ 8^(l+n) * (h*w*u+n*(v*u*p^(2*n)))) :
    y ≤ volume keepBits k ∧ y*u ≤ volume probeBits k ∧ z ≤ volume hitBits k := by
  have he := retained hv (by omega) hn hy
  refine ⟨he,visits he hu,?_⟩
  rw [Nat.mul_comm 2 n,pow_add,pow_mul,pow_two] at hz
  exact expanded hk hv (mul_bound (mul_bound hh hw) hu) hu hbits hn hn' hl hz

theorem cover_counts {u v h y z w : ℕ} (hp : 1 < p) (hb : 400000000 ≤ digits p)
    (hm : 0 < m) (hs : 0 < s)
    (hw : w ≤ volume (wordBits+1) (length p m))
    (hu : u = p^(siteBits*m))
    (hh : h ≤ volume (saveBits+2) (length p m*s))
    (hv : v ≤ volume (viewBits+3) (length p m*s))
    (hy : y * p^(colorBits*m*s) ≤ 8^(colorBits*m*s)*v)
    (hz : z * p^(tailBits*m*s+2*(colorBits*m*s)) ≤
      8^(tailBits*m*s+colorBits*m*s) *
      (h*w^s*u^s+(colorBits*m*s)*(v*u^s*p^(2*(colorBits*m*s))))) :
    y ≤ volume keepBits (length p m*s) ∧ y*u^s ≤ volume probeBits (length p m*s) ∧
    z ≤ volume hitBits (length p m*s) := by
  have ht : 3 * (tailBits*m*s+colorBits*m*s) ≤ length p m*s := by
    have e : 3*(tailBits+colorBits) ≤ digits p := le_trans (by decide) hb
    calc
      _ = 3*(tailBits+colorBits)*(m*s) := by ring
      _ ≤ digits p*(m*s) := Nat.mul_le_mul_right _ e
      _ = _ := by unfold length;ring
  have hv' := repeated_range (a:=siteBits) (m:=m) (s:=s) hp (by decide) (le_trans (by decide) hb)
  have hr := repeated_range (a:=colorBits) (m:=m) (s:=s) hp (by decide) (le_trans (by decide) hb)
  have hc := repeated_range (a:=tailBits) (m:=m) (s:=s) hp (by decide) (le_trans (by decide) hb)
  have he : u^s ≤ volume siteBits (length p m*s) := by rw [hu,←pow_mul];exact hv'.2
  exact spatial (Nat.mul_pos (length_pos hp hm) hs) ht hc.1 hr.1 hr.2
    ((Nat.pow_le_pow_left hw s).trans_eq (volume_pow ..)) he hh hv hy hz

end Seven

theorem neg_closed {V K : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    {J s b : ℕ} (g : Change K V J) :
    ∀ x ∈ (depth g).live b s, -x ∈ (depth g).live b s := by
  intro x hx
  obtain ⟨hn,hv⟩ := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _,neg_ne_zero.mpr hn,
    (Names.gain_sym g b x).trans_ne hv⟩

namespace Seven.Certificate
variable {p m s J b d a : ℕ} [Fact p.Prime] (B : Certificate p m J b)
  {C : Type} [AddCommGroup C]

theorem closed : ∀ x ∈ B.Active s, -x ∈ B.Active s := neg_closed B.g

abbrev SiteAxis (p m s : ℕ) := SiteS (H p m) (E p m) s
abbrev PointAxis (p m s : ℕ) := Color (H p m) (E p m) (U p m) s

variable (D : Input (H p m) (E p m) (U p m) C s)
  (e : SiteAxis p m s ≃+ Dig p d)
  (ell : (Fin s → U p m) ≃+ Dig p (colorBits*m*s))
  (h : PointAxis p m s ≃+ Dig p a)
  (u : C ≃+ Dig p (tailBits*m*s))

def shifts := Screen.selected B.book B.closed D e ell h u

theorem joined (hp : 400000000 ≤ digits p) (hm : 0 < m) (hs : 0 < s) :
    let P := B.shifts D e ell h u
    let k := length p m*s
    let y := (chosen B.book (B.Active s) D P).card
    y ≤ volume keepBits k ∧ y*(Fintype.card (E p m))^s ≤ volume probeBits k ∧
      (∑ d ∈ B.Active s, matchesFor B.book D P d) ≤ volume hitBits k := by
  have h₁ := (Screen.full B.book B.closed D e ell h u).1
  have h₂ := Screen.combined B.book B.closed D e ell h u
  have hs' : Fintype.card (E p m) = p^(siteBits*m) := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  dsimp only
  rw [counted]
  exact cover_counts (Fact.out : p.Prime).one_lt hp hm hs B.word hs' (B.count s)
    (B.visible s) h₁ h₂

end Seven.Certificate
end BOne
