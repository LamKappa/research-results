import RP.SF167.AtPort
import RP.SF167.TrackStage
namespace R67
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype D]
    {g : Net V E D} {P F H R : Finset E} {h : History E}
    {i j : Mask D} {d : D} {e : E} {J K I L S B N : Finset (Mask D)}
    {A : Finset D} {C C' : Finset V} {Z W : Finset (Finset V)}
    {f : Mask D → D} {u v : Mask D → ℚ} {Ω r₀ n : ℕ} {c : ℚ}
open Era
namespace Slim
open Net.Band Desk Parcel
variable [Fintype E] {x y : V}


def path (g : Net V E D) (x y : V) :=
  rawList g univ (routeGrid g univ (baseCost g univ) x y).trace

omit [Fintype D] in
theorem path_ok (hw : g.walk univ x y) :
    g.walk (path g x y) x y ∧ g.bill (path g x y) ≤ routeCost g univ (baseCost g univ) x y := by
  obtain ⟨he,_,ht⟩ := grid_spec base_nn hw
  exact ⟨he.cost.2.1,he.cost.2.2.trans_eq ht⟩

omit [Fintype D] in
theorem path_min (hw : g.walk F x y) : g.bill (path g x y) ≤ g.bill F := by
  obtain ⟨a,ha,h⟩ := Net.to_root (g:=g) (x:=x) (S:={y}) (subset_univ F)
    (fun _ hv => by rw [mem_singleton.mp hv]; exact hw)
  obtain ⟨w,hw',hq⟩ := base_code h (mem_singleton_self _)
  exact (path_ok (g.lift_walk hw (subset_univ _))).2.trans
    ((shortest (route_spec base_nn) hq).trans (hw'.trans ha))

def newEdges (g : Net V E D) (P : Finset E) (x y : V) :=
  path (prepaid g P) x y \ P

omit [Fintype D] in
theorem new_edges_ok (hw : g.walk (P ∪ F) x y) : g.walk (P ∪ newEdges g P x y) x y ∧
    g.bill (newEdges g P x y) ≤ g.bill F := by
  have h1 : (prepaid g P).walk (P ∪ F) x y := hw
  have h2 := (path_ok ((prepaid g P).lift_walk h1 (subset_univ _))).1
  have h3 := path_min h1
  unfold newEdges
  rw [after_price,after_price] at h3
  rw [show P ∪ path (prepaid g P) x y \ P = P ∪ path (prepaid g P) x y by ext; simp]
  refine ⟨g.lift_walk h2 subset_union_right,h3.trans (g.bill_mono ?_)⟩
  intro i hi
  exact (mem_union.mp (mem_sdiff.mp hi).1).resolve_left (mem_sdiff.mp hi).2

end Slim
end
end R67
