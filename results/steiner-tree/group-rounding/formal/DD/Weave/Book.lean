import DD.Weave.Phase
import DD.Early.Loan
import DD.Early.FourWay

/-! A common threshold ledger. Each child's total unused residual is
available exactly once, to its parent. At the root the discarded residual
has the favorable sign. No geometric transition is an input to the graph
algorithm. -/
namespace DD.Weave
open KSum Finset Price Clock Twig Budget Early
noncomputable section
variable {V ι : Type} [DecidableEq V]

structure Funds where
  high : ℝ
  low : ℝ

abbrev Budgeting (V : Type) := Site V → Funds

variable (A : World V ι) (R : ℝ)

def surplus : BTree V → ℝ → ℝ
  | .tip _,_ => 0
  | .fork v i a j b,w => Budget.early ((Site.mk v i a j b w).innerRed A)

def leaves (t : BTree V) (w L : ℝ) :=
  23/18*(t.cost+w) - charged A t w - Late.estate A R t w L - surplus A t w

def charge (c : Site V) :=
  Late.bill A c.i c.a c.j c.b c.w (A.rate c.tree)
def rebate (c : Site V) :=
  Late.rebate A R c.i c.a c.j c.b (A.rate c.tree)

def levy (c : Site V) :=
  2/3*(A.extra c.i*c.u + A.extra c.j*c.v') + A.extra c.tree*c.left/3
def base (c : Site V) := 4/3*A.extra c.tree*c.z

def earned (c : Site V) :=
  rebate A R c + Budget.early (c.opening A) + Budget.early (c.pressure A) +
  surplus A c.i c.a + surplus A c.j c.b + levy A c - base A c

def Priced (c : Site V) (p : Funds) :=
  A.slice c.tree * p.high + (1-A.slice c.tree)*p.low ≤ earned A R c

def Backed (C : Budgeting V) := ∀ c : Site V,
  c.OK A → c.tree.cost ≤ R → Priced A R c (C c)

def markedBill (c : Site V) (ξ : ℝ) :=
  (mass A c.i ξ - mass A c.tree ξ)*c.right +
  (mass A c.j ξ - mass A c.tree ξ)*c.left + mass A c.tree ξ*c.w

def forecast (c : Site V) (F : Funds) (L ξ : ℝ) :=
  (23/18)*c.w - c.price0 - markedBill A c ξ + Late.slope (A.rate c.tree) * Late.cap c.tree c.w L +
  base A c + phase A c.tree ξ F.high F.low - levy A c

def decideAt (C : Budgeting V) (ξ : ℝ) : BTree V → ℝ → ℝ → ℝ
  | .tip _,w,_ => (s+m)*w
  | .fork v i a j b,w,L =>
    let c := Site.mk v i a j b w
    decideAt C ξ i a c.right + decideAt C ξ j b c.left + forecast A c (C c) L ξ

variable {A R} {c : Site V} {w L : ℝ} {t : BTree V} {C : Budgeting V}

theorem leaf_eq {i : V} (h : A.Region (.tip i)) (hw : 0 ≤ w) (R L : ℝ) :
    leaves A R (.tip i) w L = (s+m)*w := by
  rw [leaves,leaf_price _ (i:=i) h.rep hw,Late.estate,surplus,BTree.cost]
  norm_num [s,Price.h,m,Price.L];ring

theorem dropRet (h : A.Region t) (hw : 0 ≤ w) :
    0 ≤ surplus A t w := by
  cases t with
  | tip => exact le_rfl
  | fork v i a j b =>
    let c := Site.mk v i a j b w
    have ok : c.OK A := ⟨h,hw⟩
    exact early_bound (Site.red_cont c A) fun _ t => ok.dividend_nonneg t.1.le

theorem add_tree (h : c.OK A) (R L : ℝ) :
    leaves A R c.tree c.w L =
      leaves A R c.i c.a c.right + leaves A R c.j c.b c.left +
      ((23/18)*c.w - c.price0 - charge A c +
        Late.slope (A.rate c.tree)*Late.cap c.tree c.w L +
        base A c + earned A R c - levy A c) := by
  rw [leaves,h.ledger,leaves,leaves,earned]
  have cst : c.tree.cost = c.i.cost+c.a+c.j.cost+c.b := rfl
  have income : Late.estate A R c.tree c.w L =
      Late.estate A R c.i c.a c.right + Late.estate A R c.j c.b c.left +
      (charge A c - Late.slope (A.rate c.tree) * Late.cap c.tree c.w L - rebate A R c) := by
    cases c; rfl
  have eq : surplus A c.tree c.w = Budget.early (c.innerRed A) := by cases c;rfl
  rw [cst,income,eq]
  ring

theorem projection (W : Blend A) (h : c.OK A) :
    W.val (markedBill A c) = charge A c := by
  unfold markedBill
  rw [Lin.add,Lin.add,Lin.times,Lin.times,Lin.times,Lin.sub,Lin.sub,W.mass_eq h.part.left,
    W.mass_eq h.part.right,W.mass_eq h.part]
  rfl

theorem available {F : Funds} (W : Blend A) (h : c.OK A) (k : Priced A R c F) (L) :
    W.val (forecast A c F L) ≤ (23/18)*c.w-c.price0-charge A c+
      Late.slope (A.rate c.tree) * Late.cap c.tree c.w L + base A c +
      earned A R c - levy A c := by
  unfold forecast
  rw [Lin.sub,Lin.add,Lin.add,Lin.add,Lin.sub,
    W.fixed,W.fixed,W.fixed,W.fixed,projection W h,W.price h.part]
  exact sub_le_sub_right (add_le_add le_rfl k) _

theorem control (W : Blend A) (ok : Backed A R C) (h : A.Region t) (hw : 0 ≤ w)
    (sz : t.cost ≤ R) (L : ℝ) :
    W.val (fun ξ => decideAt A C ξ t w L) ≤ leaves A R t w L := by
  induction t generalizing w L with
  | tip i =>
    rw [leaf_eq h hw];exact (W.fixed _).le
  | fork v i a j b x y =>
    let c := Site.mk v i a j b w
    have site : c.OK A := ⟨h,hw⟩
    have l := h.legal
    have size : c.tree.cost ≤ R := sz
    rw [BTree.cost] at sz
    have p := x h.left l.2.1 (by linarith [cost_nonneg h.right.legal,l.2.2.2,l.2.1]) c.right
    have q := y h.right l.2.2.2 (by linarith [cost_nonneg h.left.legal,l.2.2.2,l.2.1]) c.left
    have f := available W site (ok c site size) L
    change W.val (fun ξ => decideAt A C ξ i a c.right + decideAt A C ξ j b c.left +
      forecast A c (C c) L ξ) ≤ leaves A R c.tree c.w L
    rw [Lin.add,Lin.add,add_tree site]
    exact add_le_add (add_le_add p q) f

end
end DD.Weave
