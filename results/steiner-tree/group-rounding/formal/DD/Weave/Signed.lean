import DD.Weave.Funding
import DD.Weave.Wallet
/-! Bringing a real fork to (22). Every residual is debited at the
same edge, including the difference between mass and capped mass. -/
namespace DD.Weave
open KSum Price Twig Finset Budget Early
noncomputable section
variable {V ι : Type} [DecidableEq V] (A : World V ι) (ξ : ℝ)

def light (t : BTree V) := phase A t ξ δ (massLow (A.rate t))
def retainedRate (t : BTree V) := mass A t ξ - A.extra t
def oneSide (t : BTree V) :=
  if tag A ξ t = Tile.Kind.Z then massLow (A.rate t)
  else if tag A ξ t = Tile.Kind.T then s else Imax

def drift (c : Site V) :=
  (mass A c.j ξ + mass A c.tree ξ - mass A c.i ξ)*c.g +
    retainedRate A ξ c.i*c.u + retainedRate A ξ c.j*c.v' - retainedRate A ξ c.tree*c.z

def spine (c : Site V) := (23/18-h-L-2*mass A c.tree ξ)*over c.left c.w
def transfer (t : BTree V) (w L : ℝ) (n : Note) :=
  if Late.inner t then passage A (tag A ξ t) n t w L else Price.m*w

def unroll (c : Site V) (L : ℝ) (n l r : Note) :=
  forecast A c (table A c) L ξ +
    allowance A ξ c.i c.a c.right l + allowance A ξ c.j c.b c.left r -
    allowance A ξ c.tree c.w L n

variable {A ξ} {t : BTree V} {c : Site V}

theorem retained_light (m : Inner t) (A : World V ι) (ξ : ℝ) :
    retainedRate A ξ t = light A ξ t := by
  rw [retainedRate, mass,ite_eq_left ((Late.inner_iff _).mpr m),add_sub_cancel_right]
  rfl

theorem true_light (r : A.Region t) (m : Inner t) (p : InBand ξ) :
    retainedRate A ξ t =
      if tag A ξ t = Tile.Kind.Z then massLow (A.rate t) else δ := by
  rw [retainedRate,inner_mass r m p,add_sub_cancel_right]

theorem left_bound (h : A.Region t) (p : InBand ξ) :
    mass A t ξ ≤ oneSide A ξ t := by
  by_cases i : Inner t
  · rw [oneSide,ite_eq_right (tag_inner A ξ i)]
    split
    · rename_i e
      have lo : A.slice t < ξ := by
        by_contra! k; exact child_below h (Subset.refl _) k e
      rw [inner_mass h i p,ite_eq_left e,(low_case p lo).2,add_zero]
    · exact high_le h i p
  · obtain ⟨v,rfl⟩ := Late.direct (mt (Late.inner_iff _).mp i)
    rw [oneSide,tag_tip,mass];simp [Late.inner]

theorem from_below (A : World V ι) (t : BTree V) (ξ : ℝ) :
    retainedRate A ξ t ≤ mass A t ξ := sub_le_self _ (Δ_pos _)

theorem money_held (a : A.Region t) (p : InBand ξ) :
    0 ≤ retainedRate A ξ t := by
  by_cases i : Inner t
  · rw [true_light a i p]; split
    · exact le_min a.low_mass (by norm_num [δ₃,s])
    · exact δ_pos.le
  obtain ⟨v,rfl⟩ := Late.direct (mt (Late.inner_iff _).mp i)
  rw [retainedRate,mass,World.extra]
  simp only [Late.inner,Bool.false_eq_true,ite_false,Δ]
  have y := a.leaf
  change I (A.rate (.tip v)) = s at y
  rw [y];exact sub_nonneg.mpr (max_le s_bounds.1.le (sub_le_self _ δ_pos.le))

theorem leftover (A : World V ι) (ξ : ℝ) (t : BTree V) (w L) (n : Note) :
    allowance A ξ t w L n = pot A ξ t w + transfer A ξ t w L n := rfl

omit [DecidableEq V] in
theorem substance (c : Site V) (v : ℝ) :
    (c.nominal v).bare = 23/18*c.z - c.price0 +
      (Price.h+Price.L)*(c.w-c.z) := by
  have e : (c.nominal v).k = c.k := (Site.OK.k_eq (c:=c) v).symm
  have g : (c.nominal v).g = c.g := rfl
  rw [Tile.Geo.bare,e,g,Site.price0]
  simp only [Tile.Geo.energy,Tile.Geo.uStar,e]
  simp only [Site.nominal,Site.shared,Site.U,Site.leak]
  ring

theorem fork_accounts (h : c.OK A) (ξ L g : ℝ) (F : Funds) :
    forecast A c F L ξ +
      pot A ξ c.i c.a + pot A ξ c.j c.b - pot A ξ c.tree c.w =
    (c.nominal g).bare + drift A ξ c + spine A ξ c +
      Late.slope (A.rate c.tree)*Late.cap c.tree c.w L +
      phase A c.tree ξ F.high F.low := by
  have x : Late.near c.i c.a = c.left := rfl
  have y : Late.near c.j c.b = c.right := rfl
  have p : Late.near c.tree c.w = c.w+c.left := congrArg (c.w+·) h.sort
  have ae : over c.left c.w = c.w-c.z := by
    have v := (short_length c.tree c.w).1
    rw [h.sort] at v
    exact eq_sub_of_add_eq' v.symm
  have r : slack c.i c.a = c.u := rfl
  have t : slack c.j c.b = c.v' := rfl
  rw [substance c g]
  simp only [forecast,markedBill,levy,base,pot,p,x,y,r,t,h.r_eq,drift,retainedRate,spine,
    ae,Site.g,Site.rho]
  ring

theorem in_hand (h : c.OK A) (ξ L g : ℝ) (n l r : Note) :
    unroll A ξ c L n l r =
      (c.nominal g).bare + drift A ξ c + spine A ξ c +
      Late.slope (A.rate c.tree)*Late.cap c.tree c.w L +
      phase A c.tree ξ (table A c).high (table A c).low +
      transfer A ξ c.i c.a c.right l + transfer A ξ c.j c.b c.left r -
      transfer A ξ c.tree c.w L n := by
  rw [unroll,leftover,leftover,leftover]
  linarith only [fork_accounts h ξ L g (table A c)]
end
end DD.Weave
