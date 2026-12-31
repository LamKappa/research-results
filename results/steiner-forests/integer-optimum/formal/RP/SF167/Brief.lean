import RP.SF167.PrivateIncome
namespace R67.Era.Season.Scene
open Finset Parcel
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    [tune : Precision] {a : Scene g P F h Y T} {cfg : Setup}
    {A : Price.Atlas} {i j z : Mask D} {J K U W C : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}

/-- A single rejected vector and one of the actual tables. -/
structure Brief (a : Scene g P F h Y T) (cfg : Setup) (_ : Price.Atlas) where
  menu : ListOf D
  law : Law g P h menu
  duration : ∀ i ∈ menu.enabled, g.lastVisit P h i ≤ Sweep.inv*g.publicTime P h i
  close : menu.near g P h Sweep.reach
  enough : space cfg
  n : ℕ
  first : 0 < n
  large : 10^9*(n+1)*Sweep.arity n*Sweep.visits^3 ≤ baseRank
  shown : menu.enabled ⊆ Badge.displayed g P h n
  slim : ∀ i ∈ menu.enabled, (menu.packet i).items.card + 1 ≤ Sweep.arity n
  s : Mask D → ℚ
  prices : Pricing.announced g P h s
  tol : ℚ
  fee : 0 ≤ tol
  cost : (g.labels P h).card*tol=ε*g.volume h P
  failed : CoversTable g P h cfg menu (prizes g P h s tol)
  declined : ∀ x : Bid E D, Bid.certified g P x → x.claim ⊆ g.labels P h →
    dim (rows id x.claim) ≤ 3 →
    (∑ i ∈ x.claim, prizes g P h s tol i) ≤ p*g.bill x.buy

def types (a : Scene g P F h Y T) : Price.Split (Mask D) where
  known i := decide (a.known i)
  pure i := decide ((owners g P F i).card=1)

namespace Brief
variable (B : Brief a cfg A)

def panel := Pricing.display a.history (showList B.law) B.prices
def sets := B.panel.choose A
def base := B.panel.base A
def state := B.panel.state B.sets
def kind := B.panel.kind A B.sets
def price := B.panel.act A B.sets
def v (i : Mask D) := (B.price i).v
def back (i : Mask D) := (B.price i).t
def sent (i : Mask D) := B.panel.send A B.sets i
def move (i : Mask D) := Price.transfer (a.types.known i) (a.types.pure i)
    (B.state i) (B.kind i) (B.base i) (B.s i) (Pricing.fraction g P h i)
def cutoff := B.menu.enabled
def firstName (i : Mask D) := B.menu.packet i center
def singleAmount (i : Mask D) := Price.support (B.kind i) (B.state i)
    (B.s i) (Pricing.fraction g P h i)

theorem price_ok (hi : i ∈ g.labels P h) :
    Price.Paid (B.kind i) (B.s i) (Pricing.fraction g P h i)
      (B.base i) (B.state i) (B.price i) :=
  B.panel.paid A (B.panel.optimal A).1 hi

theorem range (hi : i ∈ g.labels P h) :
    0 ≤ B.back i ∧ B.back i ≤ B.v i ∧ B.v i ≤ massCap :=
  ⟨(B.price_ok hi).range.1,(B.price_ok hi).range.2.1,(B.price_ok hi).range.2.2.1⟩

theorem nonneg (i) (hi : i ∈ g.labels P h) : 0 ≤ B.v i :=
  Price.Action.credit (B.price_ok hi).range

theorem amount (hi : i ∈ g.labels P h) :
    0 ≤ B.s i ∧ B.s i ≤ Price.R := by
  have hh := B.prices i hi
  refine ⟨hh.1,hh.2.trans ?_⟩
  unfold Price.cap
  split
  · exact Auction.rQ
  exact le_rfl

theorem present (i) : (B.state i).present = true ↔ i ∈ B.menu.enabled := by
  have hh : B.sets ⊆ B.menu.enabled := (B.panel.optimal A).1
  change (B.panel.state B.sets i).present = true ↔ i ∈ B.panel.eligible
  unfold Price.Board.state
  split
  next he => exact iff_of_true rfl (hh he)
  split <;> split <;> simp_all only [Price.State.present] <;> decide

theorem isA (i) : B.state i = .A ↔ i ∈ B.sets := by
  unfold state Price.Board.state
  split_ifs <;> simp_all

theorem pref (i) : (B.kind i).preferred = Pricing.priority g P h i :=
  Price.kind_pr _ _ _

theorem full_prize (hi : i ∈ g.labels P h) :
    0 ≤ prizes g P h B.s B.tol i ∧ prizes g P h B.s B.tol i ≤ g.publicTime P h i := by
  have hv := mul_le_mul_of_nonneg_left (B.amount hi).2 p_pos.le
  exact ⟨le_max_left ..,max_le (g.public_nn ..) ((sub_le_self _ B.fee).trans
    (mul_le_of_le_one_left (g.public_nn ..) (hv.trans caps.2.1.le)))⟩

theorem sum_prize (I : Finset (Mask D)) :
    p * (∑ i ∈ I,B.s i*g.publicTime P h i) ≤
    (∑ i ∈ I,prizes g P h B.s B.tol i)+I.card * B.tol := by
  rw [mul_sum,←nsmul_eq_mul,←sum_const,←sum_add_distrib]
  exact sum_le_sum fun i _ => (mul_assoc ..).symm.trans_le (sub_le_iff_le_add.mp (le_max_right ..))

theorem miss {x : Bid E D} (hc : Bid.certified g P x) (hw : x.claim ⊆ g.labels P h)
    (hd : dim (rows id x.claim) ≤ 3) :
    p*(∑ i ∈ x.claim,B.s i*g.publicTime P h i) ≤ p*g.bill x.buy + x.claim.card * B.tol :=
  (B.sum_prize _).trans (add_le_add (B.declined _ hc hw hd) le_rfl)
end Brief
end
end R67.Era.Season.Scene
