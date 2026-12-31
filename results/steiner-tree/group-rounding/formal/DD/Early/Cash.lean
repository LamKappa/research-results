import DD.Early.Site
import DD.Correlation
import DD.Budget.Powers
namespace DD.Early
open KSum Finset Twig Budget Clock Price
noncomputable section
variable {V ι : Type} [DecidableEq V]

def wsum (A : World V ι) (t : BTree V) (w l : ℝ) :=
  A.mean l (fun S => (quote S t w).carry)
def psi (A : World V ι) (t : BTree V) (w l : ℝ) :=
  p l*q l^3*(w+t.near) + q l^2*wsum A t w l - (p l)^2*q l^2*slack t w
def charged (A : World V ι) (t : BTree V) (w : ℝ) :=
  A.first (fun S => (quote S t w).paid) + Budget.early (psi A t w)

theorem missPrice (A : World V ι) {i : V} (h : i ∈ A.U) (l) :
    A.mean l (missed i) = p l := mean_miss A.rates.toCover h l

theorem leaf_price (A : World V ι) {i : V} (h : i ∈ A.U) {w : ℝ} (hw : 0 ≤ w) :
    charged A (.tip i) w = (Price.h + L)*w := by
  have openEq : (fun S => (quote S (.tip i) w).paid) =
      (fun S => missed i S*w) := by funext S;by_cases z : i ∈ S <;> simp [quote,missed,z]
  have paid : A.first (missed i) = Price.h := by
    change Budget.early (fun l => A.mean l (missed i)) = _
    simp only [missPrice _ h];exact early_plain
  have peq : psi A (.tip i) w = fun l => density 0 3 l*w := by
    funext l
    simp [psi,density,wsum,slack,remain,BTree.near,quote,A.const,neg_nonpos.mpr hw]
  rw [charged,openEq,peq,Lin.times,Lin.times,paid,book3];ring

namespace Site
variable (c : Site V)

def both (S : Finset V) := clear {c.first,c.second} S
def firstTerm (A : World V ι) (l : ℝ) :=
  A.mean l c.spendAt + psi A c.tree c.w l - psi A c.i c.a l - psi A c.j c.b l

theorem fork_price (A : World V ι) : charged A c.tree c.w =
    charged A c.i c.a + charged A c.j c.b + Budget.early (c.firstTerm A) := by
  have paid : (fun S => (quote S c.tree c.w).paid) =
      fun S => (quote S c.i c.a).paid+(quote S c.j c.b).paid+c.spendAt S := rfl
  have u : A.first c.spendAt = Budget.early (fun l => A.mean l c.spendAt) := rfl
  rw [charged,paid,Lin.add,Lin.add,u,charged,charged]
  unfold firstTerm
  rw [Lin.sub,Lin.sub,Lin.add]
  ring

theorem open_spend (S : Finset V) :
    c.spendAt S = c.z - c.both S*c.openDrop S + (c.w-c.z)*missed c.first S := by
  have le : c.limited S ≤ c.left := (min_le_left ..).trans (min_le_left ..)
  have eq : min c.w (c.limited S) = min c.z (c.limited S) := by
    rw [z,min_assoc,min_eq_right le]
  change spend (c.first ∉ S) c.w (if c.second ∉ S then c.limited S else c.left) = _
  rw [openDrop,←eq,spend]
  by_cases l : c.first ∈ S <;> by_cases r : c.second ∈ S <;>
    simp [l,r,both,clear,missed,z,disjoint_insert_left]

variable {c} {A : World V ι}

theorem OK.remainder (h : c.OK A) (S : Finset V) :
    (quote S c.tree c.w).carry =
      missed c.second S*c.rho + (1-missed c.second S)*c.after S := by
  change remain (if c.second ∉ S then c.limited S else c.left) c.w = _
  have eq : remain c.left c.w = c.rho := by
    rw [←h.r_eq,slack,h.sort]
  by_cases l : c.second ∈ S
  · simp [l,missed,eq]
  simp only [l,not_false_eq_true,ite_true,missed,ite_false,zero_mul,zero_add,sub_zero,one_mul]
  rw [remain,after,z]
  rcases le_total c.w c.left with e|e
  · rw [min_eq_left e]
  · have small : c.limited S ≤ c.left := (h.limited_range S).2.trans (min_le_left ..)
    rw [min_eq_right e,max_eq_left (sub_nonpos.mpr (small.trans e)),
      max_eq_left (sub_nonpos.mpr small)]

end Site
end
end DD.Early
