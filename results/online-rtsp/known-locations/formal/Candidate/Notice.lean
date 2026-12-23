import Candidate.ActiveBits
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {j : V} {w : Route.Series V} {rack : V → Route.Tariff}

variable {l : Route.Bundle V} {req : V → Bool} {k : Route.Plan V}

variable {line : List V} {nn : 0 ≤ K}

variable {left : V → List V} {table : V → Nat → Rat} {done : List V} {A : Launch}


def residueAt (d : Space V) (se : List (Ball V)) (t : Stage V) (X : List V)
    (left : V → List V) (x : V) :=
  if x ∈ X ∧ (house d se t x).isSome then via d x x (left x) else 0

def waitAt (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (r : V → Rat) (time : Rat) (x : V) :=
  ((house d se t x).map (localWait d pool se t o r time)).getD 0

def tariffBill (R : Rat) (q : Nat) (b : Rat) :=
  if R=0 then 0 else min (Route.fraction q*R) b

def notice (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (X : List V) (r : V → Rat) (time : Rat) (left : V → List V)
    (table : V → Nat → Rat) (x : V) : Route.Tariff :=
  let R := residueAt d se t X left x
  ⟨face d pool se t x,R,waitAt d pool se t o r time x,fun k => tariffBill R k (table x k)⟩

def Shortened (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V) (X : List V)
    (left : V → List V) :=
  ∀ x ∈ X, ∀ a, house d se t x=some a → via d x x (left x) ≤ 3/2 * muAt d pool se t a

theorem mu_unit (h : Geometry d pool o se s t K) (all : ∀ x, x ∈ pool)
    (unit : totalPrice d pool se t=1) (m : a ∈ labelList se t) : muAt d pool se t a ≤ 1 := by
  rw [←unit,←isolate m (h.assembly.data.simple.filter _) (muAt d pool se t)]
  apply sumOn_mono;intro x _;split
  · exact Rat.le_refl
  · exact Price.nonnegative all (h.nd.filter _) d

theorem notice_trusted (h : Geometry d pool o se s t K) (all : ∀ x, x ∈ pool)
    (unit : totalPrice d pool se t=1) (short : Shortened d pool se t X left)
    (r : V → Rat) (time : Rat) (table : V → Nat → Rat) (x : V) :
    (notice d pool se t o X r time left table x).Trusted := by
  have nn := face_nonneg all h.nd d se t x
  unfold notice
  constructor
  · dsimp only;unfold residueAt;split
    · exact Route.via_pos ..
    · exact Rat.le_refl
  · dsimp only;unfold residueAt;split
    · rename_i p
      obtain ⟨a,e⟩ := Option.isSome_iff_exists.mp p.2
      have eq : face d pool se t x=muAt d pool se t a := by rw [face,e];rfl
      have := short _ p.1 _ e;grind
    · grind
  · dsimp only;unfold waitAt
    cases house d se t x with
    | none => exact Rat.le_refl
    | some a => exact Price.nonnegative all (h.nd.filter _) d
  · dsimp only;unfold face
    cases e : house d se t x with
    | none => exact (by decide +kernel : (0:Rat) ≤ 1)
    | some a => exact mu_unit h all unit (h.assembly.coarse.ok.label e)
  · intro k _;dsimp only;unfold tariffBill;split
    · rename_i e;rw [e,Rat.mul_zero];exact Rat.le_refl
    · grind

theorem on_board (h : Geometry d pool o se s t K) (all : ∀ x, x ∈ pool)
    (unit : totalPrice d pool se t=1) (short : Shortened d pool se t X left)
    (r : V → Rat) (time : Rat) (table : V → Nat → Rat) :
    Posted d pool se t o X r time (notice d pool se t o X r time left table) := by
  constructor
  · exact fun x _ => notice_trusted h all unit short r time table x
  · intro x _ eq;simp [notice,residueAt,eq]
  · exact fun a m _ => h.assembly.center_face m
  · intro a m _
    have e := (cell_iff.mp (contact_iff.mp (h.assembly.center m)).1).2
    simp [notice,waitAt,e]

end OnlineRTSP.Geo
