import DD.EarlyTree
import DD.Budget.Region
import DD.Early.Partition
/-! Uniform savings in the same open and closed port prices as the
early comparison. We keep the original (possibly positive) remainder. -/
namespace DD.Block
open KSum Finset Twig Early Price Budget
noncomputable section
structure Branch (V : Type) where
  t : BTree V
  w : ℝ

namespace Branch
variable {V : Type}

def x (X : Branch V) := X.t.near
def v (X : Branch V) := X.t.rep
def r (X : Branch V) := slack X.t X.w
def length (X : Branch V) := X.w + X.x
def cost (X : Branch V) := X.t.cost + X.w

variable [DecidableEq V]
def charge (X : Branch V) (S : Finset V) := (quote S X.t X.w).paid
def carry (X : Branch V) (S : Finset V) := (quote S X.t X.w).carry
def port (X : Branch V) (R : ℝ) (S : Finset V) := (table R S X.t).edge X.w

def Solid (X : Branch V) (R : ℝ) (S : Finset V) (d : ℝ) :=
  Early.Bound (X.port R S) (X.v ∉ S) X.length X.x X.r (X.charge S-d) (X.carry S)
def Soft (X : Branch V) (R : ℝ) (S : Finset V) (d : ℝ) :=
  (X.port R S).o ≤ X.charge S-d ∧
    (X.v ∉ S → (X.port R S).c ≤ X.charge S-d+X.carry S)
def Gain (X : Branch V) (R : ℝ) (f : Finset V → ℝ) :=
  ∀ S, X.Solid R S (f S)

variable {X Y : Branch V} {R d : ℝ} {S : Finset V}
theorem raw (X : Branch V) (g : Sorted X.t) (h : X.t.Nonneg) (z : 0 ≤ X.w)
    (R : ℝ) : X.Gain R 0 := by
  intro S;rw [Solid,Pi.zero_apply,sub_zero];exact quote_bound R S g h z
theorem Solid.soft (h : X.Solid R S d) : X.Soft R S d :=
  ⟨h.open_le,h.close_le⟩

theorem solid_join {a b : Branch V} {v : V} {w : ℝ} {p q : ℝ}
    (h : Sorted (.fork v a.t a.w b.t b.w))
    (hn : a.t.Nonneg) (w0 : 0 ≤ w) (a0 : 0 ≤ a.w)
    (l : a.Solid R S p) (r : b.Solid R S q) :
    (Branch.mk (.fork v a.t a.w b.t b.w) w).Solid R S (p+q) := by
  let T := BTree.fork v a.t a.w b.t b.w
  have i := Early.merge l r w0 (add_nonneg a0 (a.t.near_nonneg hn))
  have k : (quote S T w).paid - (p+q) =
      (a.charge S-p)+(b.charge S-q)+spend (a.v ∉ S) w
        (signal (b.v ∉ S) a.length a.r b.r a.x b.x (a.carry S) (b.carry S)) := by
    have eq (f g h : ℝ) : f+g+h-(p+q) = (f-p)+(g-q)+h := by ring
    exact eq (a.charge S) (b.charge S) (spend (a.v ∉ S) w
      (signal (b.v ∉ S) a.length a.r b.r a.x b.x (a.carry S) (b.carry S)))
  have top : T.near = a.length := near_first h
  have tag : T.rep = a.v := rep_first h
  change Early.Bound _ (T.rep ∉ S) (w+T.near) T.near (remain T.near w)
    ((quote S T w).paid - (p+q)) _
  rw [k,tag,top]
  exact i
end Branch
end
end DD.Block
