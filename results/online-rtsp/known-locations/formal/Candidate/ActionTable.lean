import Candidate.SaleProgram
import Candidate.TenderOutcome
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {l fixed need marks later line : List V} {F G : Branch.Family V} {E : Rat}

variable {vs : List V} {pending : V → Bool} {B q : Rat}

variable {left : V → List V} {done : List V} {id0 : Nat}

variable {A : Launch}

theorem recorded_budget (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (pos : 0 ≤ time)
    (inventory : Inventory d pool se t o left) (X : List V) :
    TrialBound d pool se s t o X p time left (actualTable d pool se s t o r time left) := by
  intro a m _ _ _ k z
  exact (h.budget all clock pos inventory m z).2

theorem reported (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (pos : 0 ≤ time)
    (inventory : Inventory d pool se t o left) (hit : a ∈ labelList se t)
    (active : center d se t o a ∈ X) (slot : id0 ∈ Route.shares) :
    let sales := storedSales d pool se s t o r time left
    let account := notice d pool se t o X r time left (actualTable d pool se s t o r time left)
    let x := center d se t o a
    let z := fetchSale sales x id0
    Paid d x (left x) (laterThan r time) (Route.fraction id0) z ∧
    (account x).bill id0=z.1 ∧
    z.1+(1-Route.fraction id0)*via d x x (left x) ≤ chargeTarget d pool se s t o p time a
      (Route.fraction id0) := by
  dsimp only
  rw [read_sale all _ _ _ _ _ _ _ _ _ slot]
  obtain ⟨v,z⟩ := h.budget all clock pos inventory hit slot
  refine ⟨v,?_,z⟩
  let x := center d se t o a
  have live : residueAt d se t X left x=via d x x (left x) := by
    have eq := (cell_iff.mp (contact_iff.mp (h.assembly.center hit)).1).2
    simp [residueAt,x,active,eq]
  change tariffBill (residueAt d se t X left x) id0
    (offerHere d pool se s t o r time left x id0).1=_
  rw [live,tariffBill]
  split
  · exact (v.free (by assumption)).symm
  · have := v.cap;change (min _ (offerHere d pool se s t o r time left x id0).1)=(offerHere d pool se s t o r time left x id0).1
    unfold x at *;grind

def settled (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V) (o : V)
    (done : List V) (A : Launch) (r : V → Rat) (time : Rat) (left : V → List V) (K : Rat) (nn : 0 ≤ K) :=
  (storedSales d pool se s t o r time left,
    answer d pool se t o done A r time left (actualTable d pool se s t o r time left) K nn)

def Supported (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (done : List V) (A : Launch) (r : V → Rat) (time : Rat) (left : V → List V)
    (C K : Rat) (nn : 0 ≤ K) :=
  let goods := settled d pool se s t o done A r time left K nn
  let rack := current d pool se t o done r time left (actualTable d pool se s t o r time left)
  let addr := survivors pool o (project d se t o) done
  ServesPoints d pool se t o r time done A rack C goods.2.1 ∧
  0 ≤ goods.2.2 ∧ goods.2.2 ≤ delta C A.x+100*errorLimit C ∧
    ∀ a ∈ labelList se t, let x := center d se t o a
      x ∈ addr → ∀ k ∈ Route.shares,
      let ticket := fetchSale goods.1 x k
      Paid d x (left x) (laterThan r time) (Route.fraction k) ticket ∧
        (rack x).bill k=ticket.1

theorem Geometry.supported (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (pos : 0 ≤ time) (unseen : ∃ v ∈ pool, time < r v)
    (finished : ∀ z ∈ done, r z ≤ time)
    (short : Shortened d pool se t (survivors pool o (project d se t o) done) left)
    (inventory : Inventory d pool se t o left)
    (near : Near d (backbone d pool se t o) o line) (unit : totalPrice d pool se t=1)
    (small : via d o o line ≤ 45/100) (nn : 0 ≤ K) (legal : A.Legal)
    (x0 : A.x=via d o o line) (when0 : time=trigger A) (lo : 0 ≤ A.a) (hi : A.a ≤ 1/5)
    (remain : A.length ≤ A.x-A.y)
    (first : FirstTour A (delta C A.x) (errorLimit C) (overrun (outward d se t o p) A.x)) :
    Supported d pool se s t o done A r time left C K nn := by
  have g := h.issue all clock pos unseen finished short (recorded_budget h all clock pos inventory _)
    near unit small nn legal x0 when0 lo hi remain first
  refine ⟨g.1,g.2.1,g.2.2,?_⟩
  intro a hit x act k m
  have result := reported h all clock pos inventory hit act m
  exact ⟨result.1,result.2.1⟩

end OnlineRTSP.Geo
