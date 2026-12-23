import Candidate.TenderMachine
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {j : V} {w : Route.Series V} {rack : V → Route.Tariff}

variable {l : Route.Bundle V} {req : V → Bool} {k : Route.Plan V}

variable {line : List V} {nn : 0 ≤ K}

variable {left : V → List V} {table : V → Nat → Rat} {done : List V} {A : Launch}


def TrialBound (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (X : List V) (p : List (V × Rat)) (time : Rat) (left : V → List V)
    (table : V → Nat → Rat) : Prop :=
  ∀ a ∈ labelList se t, let x := center d se t o a
    x ∈ X → 0 < via d x x (left x) → ∀ k ∈ Route.shares,
      table x k+(1-Route.fraction k)*via d x x (left x) ≤
        (1-Route.fraction k)*original d se t o p a+Route.fraction k*younger d se t o p time a+
          muAt d pool se t a/2+premium d pool se s t o p a

theorem price_trial (h : Geometry d pool o se s t K) (all : ∀ x, x ∈ pool)
    (c : TrialBound d pool se s t o X p time left table) (r : V → Rat) :
    Benchmark d pool se s t o X p time (notice d pool se t o X r time left table) := by
  intro a hit inside k m
  have e := (cell_iff.mp (contact_iff.mp (h.assembly.center hit)).1).2
  let v := center d se t o a
  have eq : residueAt d se t X left v=via d v v (left v) := by
    simp [residueAt,v,inside,e]
  have value := h.assembly.center_face hit
  change tariffBill (residueAt d se t X left v) k (table v k)+
    (1-Route.fraction k)*residueAt d se t X left v ≤
    (1-Route.fraction k)*original d se t o p a+Route.fraction k*younger d se t o p time a+
      face d pool se t (center d se t o a)/2+premium d pool se s t o p a
  rw [value,eq,tariffBill]
  split
  · rename_i z
    rw [z,Rat.mul_zero]
    have y : 0 ≤ younger d se t o p time a := nn_sum (fun _ _ => internal_positive ..)
    have i : 0 ≤ original d se t o p a := nn_sum (fun _ _ => internal_positive ..)
    have u : 0 ≤ muAt d pool se t a := Price.nonnegative all (h.nd.filter _) _
    obtain ⟨a0,b0⟩ := Route.fraction_span m
    have := Rat.mul_nonneg (Rat.le_of_lt a0) y
    have := Rat.mul_nonneg (show 0 ≤ 1-Route.fraction k by grind) i
    have := premium_nn d pool se s t o p a
    grind
  · rename_i z
    have pos : 0 < via d v v (left v) := by have := Route.via_pos d v v (left v);grind
    exact Rat.le_trans (Rat.add_le_add_right.mpr (show min (Route.fraction k*via d v v (left v)) (table v k) ≤ table v k by grind)) (c a hit inside pos k m)

theorem Geometry.issue (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (pos : 0 ≤ time) (unseen : ∃ v ∈ pool, time < r v)
    (finished : ∀ z ∈ done, r z ≤ time)
    (short : Shortened d pool se t (survivors pool o (project d se t o) done) left)
    (history : TrialBound d pool se s t o (survivors pool o (project d se t o) done) p time left table)
    (near : Near d (backbone d pool se t o) o line) (unit : totalPrice d pool se t=1)
    (small : via d o o line ≤ 45/100) (nn : 0 ≤ K) (legal : A.Legal)
    (x0 : A.x=via d o o line) (when0 : time=trigger A) (lo : 0 ≤ A.a) (hi : A.a ≤ 1/5)
    (remain : A.length ≤ A.x-A.y)
    (first : FirstTour A (delta C A.x) (errorLimit C) (overrun (outward d se t o p) A.x)) :
    let rack := current d pool se t o done r time left table
    let result := answer d pool se t o done A r time left table K nn
    ServesPoints d pool se t o r time done A rack C result.1 ∧
    0 ≤ result.2 ∧ result.2 ≤ delta C A.x+100*errorLimit C := by
  have k := h.schedule all clock pos unseen finished (on_board h all unit short r time table)
    (price_trial h all history r) near unit small nn legal x0 when0 lo hi remain first
  exact ⟨k,k.1.span⟩

end OnlineRTSP.Geo
