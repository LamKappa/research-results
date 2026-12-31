import DD.Weave.Balance
/-! The sharing of the pair excess with a low four-contact request.
The claw on either side consists of a pair of actual leaves. -/
namespace DD.Weave
open KSum Finset Price Twig Clock Early Budget
noncomputable section

variable {V ι : Type} [DecidableEq V] (A : World V ι) (c : Site V)
def correlations := Early.cross A c.first c.second (trigger c.i) (trigger c.j)
def extraLate := max 0 (e₃+e₄-correlations A c)
def rider := max 0 (19/1000-extraLate A c)
def span := min c.o (max 0 (c.left-max c.a c.b))
def twinMoney : Funds := ⟨9/100*(c.lenL+c.lenR)+15/1000*c.o+45/1000*c.overlapPay,
  rider A c*span c⟩

variable {A c}
theorem no_delta (x : ℝ) (h : θ x < 1) : Δ x = 0 := by
  have l : I x < δ := by
    by_contra! z;exact h.ne (θ_full z)
  exact max_eq_left (sub_nonpos.mpr l.le)

theorem surplus4 (h : c.OK A) :
    let t := A.slice c.tree
    let a := c.fourExtra A
    let b := rider A c
    15/1000*t+(1-t)*b ≤ a+c.bns A 1 ∧
    (15/1000+45/1000)*t+(1-t)*b ≤ a+c.bns A 0 := by
  intro t a b
  have x := c.both_full.1
  have y := c.both_full.2
  have i := Site.OK.on_left c
  have j := Site.OK.on_right c
  have note (k : ℕ) :
      a+c.bns A k =
      fourCost A c.first c.second (trigger c.i) (trigger c.j) k - c.common A := by
    unfold fourCost Site.bns
    dsimp only [a,Site.fourExtra];ring
  rw [note 1,note 0]
  obtain ⟨q0,q1⟩ := four_lower h.part.sub (h.part.substantial trivial).le x y i j
  change c.common A+1/10*t ≤ _ at q0
  change c.common A+36/1000*t ≤ _ at q1
  have z : 0 ≤ t ∧ t ≤ 1 := θ_bounds _
  have flat (u : (1-t)*b=0) :
      15/1000*t+(1-t)*b ≤ fourCost A c.first c.second (trigger c.i) (trigger c.j) 1-c.common A ∧
      (15/1000+45/1000)*t+(1-t)*b ≤
      fourCost A c.first c.second (trigger c.i) (trigger c.j) 0-c.common A := by
    constructor <;> linarith [z.1]
  rcases z.2.eq_or_lt with e|e
  · exact flat (by rw [e];ring)
  rcases max_choice 0 (19/1000-extraLate A c) with r|r
  · exact flat (by rw [show b = 0 from r,mul_zero])
  have g : c.common A = 0 := by
    have g := no_delta (A.rate c.tree) e
    change 4/3*Δ (A.rate c.tree) = _
    rw [g,mul_zero]
  rw [g,zero_add] at q0 q1
  rw [g,sub_zero,sub_zero]
  obtain ⟨l,k⟩ := Early.adjacent (h.part.sub x) (h.part.sub y) (h.part.sub i) (h.part.sub j)
  have spare : 219/10000-correlations A c ≤ extraLate A c :=
    (sub_le_sub_right extra_lower.2.2.2.2.le _).trans (le_max_right ..)
  change b = _ at r
  rw [r]
  constructor
  · linarith only [weak_split z.1 z.2 l q1 spare]
  · linarith only [strong_split z.1 z.2 k q0 spare]

theorem compensation (h : c.OK A) (left : Late.cherry c.i) (right : Late.cherry c.j) :
    Lights A c (twinMoney A c) := by
  have il := Late.cherry_height left h.part.left.legal h.part.legal.2.1
  have jr := Late.cherry_height right h.part.right.legal h.part.legal.2.2.2
  have z : c.len4 = c.o := by
    rw [Site.len4,Site.level4,il,jr,zero_add,sub_zero,max_eq_right h.overlap_range.1]
  obtain ⟨mx,my,_⟩ := (Site.adjusted h 0).resolve_right (lt_irrefl _)
  obtain ⟨a,b⟩ := surplus4 h
  have oa := mul_le_mul_of_nonneg_right a (sub_nonneg.mpr my)
  have ob := mul_le_mul_of_nonneg_right b mx
  have o := h.pay_open
  have p := Site.mixed_cost h
  rw [z] at o
  change base A c + _ + _ + _ ≤ _ at o
  obtain ⟨s,t⟩ := children0 h
  have r3 := mul_le_mul_of_nonneg_right (support_cost h (Site.OK.on_left c))
    (show 0 ≤ c.lenL from le_max_left ..)
  have r4 := mul_le_mul_of_nonneg_right (support_cost h (Site.OK.on_right c))
    (show 0 ≤ c.lenR from le_max_left ..)
  have spatial : span c ≤ c.o := min_le_left ..
  have nt : 0 ≤ 1-A.slice c.tree := sub_nonneg.mpr (θ_bounds _).2
  have use := mul_le_mul_of_nonneg_left spatial
    (mul_nonneg nt (show 0 ≤ rider A c from le_max_left ..))
  unfold Lights
  dsimp only [twinMoney]
  linarith only [oa,ob,o,p,s,t,r3,r4,use]

end
end DD.Weave
