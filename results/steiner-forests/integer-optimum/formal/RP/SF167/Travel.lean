import RP.SF167.DeskTrace
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}
namespace Band
variable {q : V → V → ℚ} {m n k : ℕ} {d : Table g N p L}




theorem floyd_default (q : V → V → ℚ) (h : ¬g.walk N x y) (l : List V) :
    floyd g N q l x y = q x y := by
  induction l with
  | nil =>
    have hne : x≠y := fun he => h (by rw [he]; exact g.walk_self _ _)
    simp only [floyd,ite_eq_right hne]
  | cons v l ih =>
    rw [floyd,relax,ite_eq_right (fun he => h (g.walk_trans he.1 he.2))]
    exact ih

variable [Fintype V]

/-- One finite cached row provides both the numeric quote and a readback.
Unreachable pairs are not used. Store the old numeric convention for them. -/
@[noinline] def allPaths (g : Net V E D) (N : Finset E) (q : V → V → ℚ) :=
  Desk.Note.prepared q (@Finset.serial V g.data.codeV univ) (Desk.can g N) (Fintype.card V)

def readPath (g : Net V E D) (N : Finset E) (q : V → V → ℚ)
    (arr : List ((V × V) × Desk.Note V ℚ)) (x y : V) :=
  if Desk.can g N x y then Desk.fetch (⟨[],0⟩ : Desk.Note V ℚ) arr x y else ⟨[],q x y⟩

def routeGrid (g : Net V E D) (N : Finset E) (q : V → V → ℚ) :=
  readPath g N q (allPaths g N q)

def routeCost {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
    (g : Net V E D) (N : Finset E) (q : V → V → ℚ) :=
  let rows := routeGrid g N q
  fun x y => (rows x y).fee

theorem route_read (q : V → V → ℚ) (hw : g.walk N x y) :
    routeGrid g N q x y = Desk.tripNote g N q x y := by
  rw [routeGrid,readPath]
  exact ite_eq_left ((Desk.can_test _ _ _ _).mpr hw)

theorem route_eq (h0 : ∀ x y, g.walk N x y → 0 ≤ q x y) :
    routeCost g N q = floydCost g N q := by
  funext x y
  dsimp only [routeCost]
  by_cases hw : g.walk N x y
  · rw [route_read q hw]
    exact (Desk.flight_min h0 hw).2.2
  simp only [routeGrid,readPath,ite_eq_right (mt (Desk.can_test _ _ _ _).mp hw)]
  exact (floyd_default _ hw _).symm

theorem route_spec (h0 : ∀ x y, g.walk N x y → 0 ≤ q x y) :
    Routes g N q univ (routeCost g N q) := by
  rw [route_eq h0]
  exact floyd_all h0

namespace Desk

theorem trip_spec (hn : ∀ x y, g.walk N x y → 0 ≤ q x y)
    (hw : g.walk N x y) :
    let j := tripNote g N q x y
    Flight g N q x y j ∧ j.trace.length ≤ Fintype.card V + 1 ∧
      j.fee = routeCost g N q x y := by
  rw [route_eq hn]
  exact flight_min hn hw

theorem grid_spec (hn : ∀ x y, g.walk N x y → 0 ≤ q x y)
    (hw : g.walk N x y) :
    let j := routeGrid g N q x y
    Flight g N q x y j ∧ j.trace.length ≤ Fintype.card V + 1 ∧
      j.fee = routeCost g N q x y := by
  rw [route_read _ hw]
  exact trip_spec hn hw

end Desk
end Band
end
end R67.Net
