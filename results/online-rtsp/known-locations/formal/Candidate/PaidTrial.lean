import Candidate.BoughtLoss
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {l fixed need marks later line : List V} {F G : Branch.Family V} {E : Rat}

variable {vs : List V} {pending : V → Bool} {B q : Rat}

variable {left : V → List V} {done : List V} {id0 : Nat}


structure Inventory (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V) (o : V)
    (left : V → List V) : Prop where
  once : ∀ a ∈ labelList se t, (left (center d se t o a)).Nodup
  localMarks : ∀ a ∈ labelList se t, left (center d se t o a) ⊆ cell d pool se t a
  offRoot : ∀ a ∈ labelList se t, center d se t o a ∉ left (center d se t o a)

abbrev Sale (V : Type) := Rat × List V × List V

def purchase (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (a : Ball V) (r : V → Rat) (time : Rat) (left : V → List V) (k : Nat) : Sale V :=
  let x := center d se t o a
  let q := Route.fraction k
  let p := action d pool se s t o a r time (left x) q
  (trialLoss d x (left x) q p,p)

def offerHere (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (r : V → Rat) (time : Rat) (left : V → List V) (x : V) (k : Nat) : Sale V :=
  ((house d se t x).map (fun a => purchase d pool se s t o a r time left k)).getD (0,[],[])

def actualTable (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (r : V → Rat) (time : Rat) (left : V → List V) (x : V) (k : Nat) :=
  (offerHere d pool se s t o r time left x k).1

def storedSales (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (r : V → Rat) (time : Rat) (left : V → List V) :=
  Stored.save pool (fun x => Stored.save Route.shares (offerHere d pool se s t o r time left x))

def fetchSale (u : Stored.Table V (Stored.Table Nat (Sale V))) (x : V) (k : Nat) :=
  Stored.lookup (0,[],[]) (Stored.lookup [] u x) k

theorem read_sale (full : ∀ v, v ∈ pool) (d : Space V) (se : List (Ball V))
    (s t : Stage V) (o : V) (r : V → Rat) (time : Rat) (left : V → List V) (x : V)
    (m : id0 ∈ Route.shares) :
    fetchSale (storedSales d pool se s t o r time left) x id0 =
      offerHere d pool se s t o r time left x id0 := by
  rw [fetchSale,storedSales,Stored.saved _ (full x),Stored.saved _ m]

structure Paid (d : Space V) (x : V) (need : List V) (pending : V → Bool)
    (q : Rat) (v : Sale V) : Prop where
  performed : Excursion.Duties need pending v.2
  real : v.1=trialLoss d x need q v.2
  cap : v.1 ≤ q*via d x x need
  floor : 0 ≤ v.1+(1-q)*via d x x need
  free : via d x x need=0 → v.1=0

theorem sale_center (h : Pairing d pool se s t o) (hit : a ∈ labelList se t)
    (r : V → Rat) (time : Rat) (left : V → List V) (k : Nat) :
    offerHere d pool se s t o r time left (center d se t o a) k=
      purchase d pool se s t o a r time left k := by
  rw [offerHere,(cell_iff.mp (contact_iff.mp (h.center hit)).1).2];rfl

theorem Geometry.budget (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (pos : 0 ≤ time)
    (inventory : Inventory d pool se t o left) (hit : a ∈ labelList se t) (slot : id0 ∈ Route.shares) :
    let x := center d se t o a
    let q := Route.fraction id0
    let ticket := offerHere d pool se s t o r time left x id0
    Paid d x (left x) (laterThan r time) q ticket ∧
      ticket.1+(1-q)*via d x x (left x) ≤ chargeTarget d pool se s t o p time a q := by
  obtain ⟨lo,hi⟩ := Route.fraction_span slot
  have ⟨auth,limit,cost⟩ := h.buy all clock pos hit (inventory.once _ hit)
    (inventory.localMarks _ hit) (inventory.offRoot _ hit) (Rat.le_of_lt lo) (by grind)
  dsimp only
  rw [sale_center h.assembly hit]
  suffices b : ∀ (x : V) (l : List V) (q : Rat) (z : List V × List V),
      trialLoss d x l q z ≤ q*via d x x l →
      0 ≤ trialLoss d x l q z+(1-q)*via d x x l ∧
      (via d x x l=0 → trialLoss d x l q z=0) by
    have j := b _ _ _ _ limit
    exact ⟨⟨auth,rfl,limit,j.1,j.2⟩,cost⟩
  intro x l q z lim
  have f : 0 ≤ trialLoss d x l q z+(1-q)*via d x x l := by
    have := Route.via_pos d x x z.2;unfold trialLoss Excursion.outlay;grind
  refine ⟨f,?_⟩
  intro eq;rw [eq,Rat.mul_zero] at lim f;grind

end OnlineRTSP.Geo
