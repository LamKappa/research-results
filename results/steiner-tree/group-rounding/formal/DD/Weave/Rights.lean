import DD.Weave.Wallet
import DD.Weave.Balance
import DD.Early.Joint
namespace DD.Weave
open KSum Early Price Budget Twig Clock
noncomputable section

variable {V ι : Type} [DecidableEq V] {A : World V ι} {t : BTree V} {c : Site V}
    {w d p : ℝ}

/-- Total child pressure a parent may spend after the clipping charge. -/
def rights (t : BTree V) (w d : ℝ) := max 0 (spot t w - E₂*max 0 d)
def west (c : Site V) := rights c.i c.a (c.d-c.v')
def east (c : Site V) := rights c.j c.b (c.d-c.u)
def plain (A : World V ι) (c : Site V) :=
  sideMoney A c + (Budget.early (c.opening A)-base A c)
def sigmaCharge (A : World V ι) (c : Site V) :=
  3/5*(c.same A*E*c.o)

theorem paid2 (k : A.Region t) (b : 0 ≤ w) (d : ℝ) :
    rights t w d ≤ allot A 2 t w (max 0 d)+surplus A t w := by
  rw [rights]
  refine max_le (add_nonneg (allot_nn ..) (dropRet k b)) ?_
  cases t with
  | tip i =>
    have e : spot (.tip i) w = 0 := rfl
    rw [e]
    have pn := Price.early.1.trans Price.early.2.1
    exact (sub_nonpos.mpr (mul_nonneg pn.le (le_max_left ..))).trans
      (add_nonneg (allot_nn ..) (dropRet k b))
  | fork x i l j r =>
    let y := Site.mk x i l j r w
    have ok : y.OK A := ⟨k,b⟩
    refine (ok.loan2 (max 0 d)).trans (add_le_add le_rfl ?_)
    change Budget.early (y.stake A 2 (max 0 d)) ≤ Budget.early (y.innerRed A)
    exact Budget.compare (by fun_prop) (by fun_prop) (fun _ h => (ok.stake_bounds _ _ h.1.le).2)

theorem six (h : c.OK A) : west c + east c ≤ sideMoney A c := by
  have a : west c ≤ allot A 2 c.i c.a c.di+surplus A c.i c.a :=
    paid2 h.part.left h.part.legal.2.1 _
  have b : east c ≤ allot A 2 c.j c.b c.dj+surplus A c.j c.b :=
    paid2 h.part.right h.part.legal.2.2.2 _
  rw [sideMoney];linarith only [a,b,h.both_share]

theorem rights_plain (h : c.OK A) : west c + east c ≤ plain A c :=
  (six h).trans (le_add_of_nonneg_right (sub_nonneg.mpr (base_reward h)))

theorem rights_half (h : c.OK A) (m : InBand p) (z : tag A p c.tree = Tile.Kind.Z) :
    2/5*(west c + east c) + sigmaCharge A c ≤ plain A c := by
  have d : A.slice c.tree < p :=
    lt_of_not_ge (fun e => child_below h.part (Finset.Subset.refl _) e z)
  have b0 : base A c = 0 := by
    have u := (low_case m d).2
    rw [base,u];ring
  have a : west c ≤ allot A 2 c.i c.a c.di+surplus A c.i c.a :=
    paid2 h.part.left h.part.legal.2.1 _
  have b : east c ≤ allot A 2 c.j c.b c.dj+surplus A c.j c.b :=
    paid2 h.part.right h.part.legal.2.2.2 _
  rw [plain,sideMoney,b0,sigmaCharge]
  linarith only [a,b,(children0 h).1,(children0 h).2,h.half_share]

end
end DD.Weave
