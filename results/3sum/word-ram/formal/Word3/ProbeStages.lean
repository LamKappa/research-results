import Word3.ProbeLevel

/-! Stage (33) before tail selection and stage (34) along a sequence of
actual rank-selected tail rows, using the fixed shift matrix throughout. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000
namespace Word3.Probe.Axes
open Orbit Orbit.Shifts

variable {p m a z : ℕ}

variable [Fact p.Prime] {b : Fixed p (25*m)} {α : Type} [DecidableEq α]
    {m₀ n v : ℕ} (X : Rank.Data α p m₀)

def base (p m a : ℕ) [Fact p.Prime] (X : Rank.Data α p m₀) := middle (split p m a) X rankOrder

def step (b : Fixed p (25*m)) (a : ℕ) (X : Rank.Data α p m₀) (v : ℕ) :=
  tailMap b (candidate b a) X (split p m a) rankOrder v

def after (b : Fixed p (25*m)) (a : ℕ) (X : Rank.Data α p m₀) (v : ℕ) :=
  projected X (base p m a X) (step b a X v)

def tried (b : Fixed p (25*m)) (a : ℕ) (X : Rank.Data α p m₀) (v : ℕ)
    (i : Rank.Index p m₀ (2*rankOrder)) :=
  projected X (base p m a X) (trialMap b (candidate b a) X (split p m a) rankOrder v i)

def cheap (b : Fixed p (25*m)) (a : ℕ) (X : Rank.Data α p m₀) (v : ℕ)
    (i : Rank.Index p m₀ (2*rankOrder)) :=
  (checks b (candidate b a) X (split p m a) rankOrder v).second.Pass i

def countWeight (b : Fixed p (25*m)) (L : Physical p m a α v) :=
  ∑ j : Level p (directRows p m a), W b (candidate b a) L
    (rightAt p m a) (leftAt p m a v) (Nat.le_of_lt_succ j.isLt) * 2^(bitsPer p m a-j.val)

theorem cheap_count (b : Fixed p (25*m)) (a v : ℕ) (i : Rank.Index p m₀ (2*rankOrder)) :
    cheap b a X v i ↔
      countWeight b (tried b a X v i) * p ≤ 8 * countWeight b (after b a X v) :=
  test_by_lengths b (candidate b a) X (split p m a) rankOrder v
    (rightAt p m a) (leftAt p m a v) (leftAt p m a (v+1)) i

structure Input (X : Rank.Data α p m₀) (z : ℕ) : Prop where
  valid : X.Valid
  sizes : X.Sizes (z^Scale.reserve)
  dimension : m₀ ≤ z

theorem bounded (h : Grid p m a z) (hx : Input X z)
    (y : Rank.Dig p m₀ →ₗ[ZMod p] Rank.Dig p v) :
    Bounded (projected X (base p m a X) y) z := by
  obtain ⟨h1,h2,h3⟩ := middle_caps (split p m a) X y
    hx.valid hx.sizes (by decide : 0 < rankOrder) (h.enough le_rfl hx.dimension)
  exact ⟨⟨hx.sizes.left,hx.sizes.right,hx.sizes.target⟩,h1,h2,h3⟩

omit [DecidableEq α] in
theorem initial_grid (h : Grid p m a z) (hb : Ready b) :
    initialScore (p:=p) (d:=directRows p m a) (I:=Fin a) b rankOrder (cap z) ≤ z^35595215 := by
  have hs := times (times h.ell_bound (times (pass_grid h hb) h.initial_size)) h.ell_pow
  rw [show 2+(983202+31848810)+2763201=35595215 by decide] at hs
  exact hs

omit [DecidableEq α] in
theorem screen_grid (h : Grid p m a z) (hb : Ready b) {q : ℕ}
    (hv : v ≤ tailRows p m a)
    (hs : q * p^tailRows p m a ≤
      8^v * initialScore (p:=p) (d:=directRows p m a) (I:=Fin a) b rankOrder (cap z)) :
    q ≤ z^29368018 := by
  have hun := times (h.tail_eights hv) (initial_grid h hb)
  have hd := (Nat.mul_le_mul_left q h.dimensions.2.2.2.2.1).trans (hs.trans hun)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos h.pos (n:=Scale.Y))
  rw [←pow_add]
  rwa [show 3+35595215 = 29368018+Scale.Y by decide] at hd

def selected (p m a v : ℕ) :=
  Rank.chosenLevel (bitsPer p m a) (p^v) (p^tailRows p m a)

def actualW (b : Fixed p (25*m)) (L : Physical p m a α v) :=
  W b (candidate b a) L (rightAt p m a) (leftAt p m a v)
    (Nat.le_of_lt_succ (selected p m a v).isLt)

theorem work_after (h : Grid p m a z) (hb : Ready b) (hx : Input X z)
    (hv : v ≤ tailRows p m a) : actualW b (after b a X v) ≤ z^29368018 := by
  have hx' := level34 b (candidate b a) X (split p m a) rankOrder v
    (rightAt p m a) (leftAt p m a v) h.pbig hx.valid hx.sizes (by decide)
    (h.enough le_rfl hx.dimension) (p^tailRows p m a)
  exact screen_grid h hb hv hx'

theorem work_trial (h : Grid p m a z) (hb : Ready b) (hx : Input X z)
    (hv : v+1 ≤ tailRows p m a) (i : Rank.Index p m₀ (2*rankOrder))
    (ok : cheap b a X v i) : actualW b (tried b a X v i) ≤ z^29368018 := by
  have hx' := trial34 b (candidate b a) X (split p m a) rankOrder v
    (rightAt p m a) (leftAt p m a (v+1)) h.pbig hx.valid hx.sizes (by decide)
    (h.enough le_rfl hx.dimension) (p^tailRows p m a) i ok
  exact screen_grid h hb hv hx'

end Word3.Probe.Axes
