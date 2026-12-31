import DD.Weave.Send
import DD.Weave.Stripe
import DD.Early.Read

namespace DD.Weave
open KSum Price Budget Twig Early
noncomputable section
variable {V ι : Type} [DecidableEq V] (A : World V ι)

def segment (c : Site V) (t : BTree V) (w : ℝ) := index c.z (slack t w)
def lo (c : Site V) (t : BTree V) (w : ℝ) :=
  (Tile.Job.loEdge (segment c t w):ℝ) * slack t w
def hi (c : Site V) (t : BTree V) (w : ℝ) :=
  (Tile.Job.loEdge (segment c t w+1):ℝ) * slack t w
def receipt : BTree V → ℝ → ℝ → ℝ → ℝ
  | .tip _,_,_,_ => 0
  | .fork v i a j b,w,l,u => (Site.mk v i a j b w).highPay l u

def day (c : Site V) (t : BTree V) (w : ℝ) : Funds :=
  ⟨if Late.cherry t then 9/100*min c.z (slack t w)
    else receipt t w (lo c t w) (hi c t w), windowPay A c t w⟩
def single (c : Site V) (z : V) (t : BTree V) (w : ℝ) :=
  (day A c t w).add (nights A c z t w)

variable {A} {c y : Site V} {t : BTree V} {z : V} {w R : ℝ}

theorem interior_bound (h : c.OK A) (u : Sole c z t w) :
    lo c t w ≤ c.d ∧ c.d ≤ hi c t w ∧ 0 ≤ lo c t w := by
  have q := below _ _ h.z0 (show 0 ≤ slack t w from le_max_left ..)
  have dom := (Tile.edges (segment c t w)).1
  rw [u.root_eq h]
  exact ⟨q.2.1,q.2.2.1,mul_nonneg (by exact_mod_cast dom) (le_max_left ..)⟩

theorem fuel (h : c.OK A) (u : Sole c z y.tree y.w) :
    Budget.early (y.innerRed A) ≤ surplus A c.i c.a + surplus A c.j c.b := by
  obtain ⟨l,r⟩ := children0 h
  have e : surplus A y.tree y.w = Budget.early (y.innerRed A) := by cases y;rfl
  rw [←e]
  rcases u with ⟨_,k,t⟩|⟨_,k,t⟩
  · rw [←k,←t];exact le_add_of_nonneg_left l
  · rw [←k,←t];exact le_add_of_nonneg_right r

theorem daytime (h : c.OK A) (u : Sole c z t w) (inn : Inner t) : Lights A c (day A c t w) := by
  obtain ⟨hi,wt⟩ := u.child h
  unfold Lights
  dsimp only [day]
  split
  · rename_i cc
    have p := u.triple_band h
    rw [Site.threeExtra] at p
    have e : windowWidth c t w = min c.z (slack t w) := by
      rw [windowWidth,Late.cherry_height cc hi.legal wt,sub_zero,max_eq_right
        (le_min h.z0 (show 0 ≤ slack t w from le_max_left ..))]
    have basic : c.common A*c.z = base A c := rfl
    obtain ⟨l,r⟩ := children0 h
    rw [e,basic] at p
    rw [windowPay,e]
    linarith only [p,l,r,h.pressure_integral]
  · cases t with
    | tip => exact False.elim inn
    | fork v i a j b =>
      let y := Site.mk v i a j b w
      have yu : Sole c z y.tree y.w := u
      have child : y.OK A := ⟨hi,wt⟩
      obtain ⟨l,r,h0⟩ := interior_bound h yu
      obtain ⟨a,b,x,out⟩ := child.read h0
      have q := yu.boosted out h l (l.trans r) r
      have f := fuel h yu
      change base A c + _ + _ ≤ _ at q
      change A.slice c.tree*y.highPay (lo c y.tree y.w) (Weave.hi c y.tree y.w) +
        (1-A.slice c.tree)*windowPay A c y.tree y.w ≤ _
      linarith only [q,f]

theorem single_budget (h : c.OK A) (u : Sole c z t w)
    (inn : Inner t) (sz : c.tree.cost ≤ R) : Priced A R c (single A c z t w) :=
  unite (daytime h u inn) (night_price h u inn sz)
end
end DD.Weave
