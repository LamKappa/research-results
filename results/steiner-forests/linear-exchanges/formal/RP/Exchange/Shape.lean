import RP.Exchange.Expansion
import Research.Graph
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-! An arm has n ordinary leaves and two end leaves. Every old edge is
indexed by its lower endpoint. Every new edge is indexed by its terminal. -/
namespace Exchange
open Finset
open scoped Classical
noncomputable section
variable {d b n : ℕ}

abbrev Tip (n : ℕ) := Fin n ⊕ Bool
abbrev Stem (n : ℕ) := Fin (n+1)
abbrev Branch (n : ℕ) := Stem n ⊕ Tip n
abbrev Leaf (d b n : ℕ) := Arm d b × Tip n
abbrev Old (d b n : ℕ) := Arm d b × Branch n
abbrev Part (d b n : ℕ) := Option (Old d b n)
abbrev Vertex (d b n : ℕ) := Part d b n ⊕ Hub d b
abbrev Edge (d b n : ℕ) := Old d b n ⊕ Leaf d b n

structure Diagram (d b n : ℕ) where
  π : Draw d b
  order : Rail d → Tip n ≃ Layer d
  last : ∀ i u, order i (.inr u) = (i,u)

theorem diagram_of_draw (π : Draw d b) (hn : n+2 = 2*d) :
    ∃ g : Diagram d b n, g.π = π := by
  have he : Fintype.card (Tip n) = Fintype.card (Layer d) := by
    rw [layer_size,← hn]
    simp [Tip]
  let e := Fintype.equivOfCardEq he
  have h (i : Rail d) : ∃ f : Tip n ≃ Layer d, ∀ u : Bool, f (.inr u) = (i,u) := by
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
      (fun u : Bool => e (.inr u)) (fun u => (i,u))
      (fun _ _ hh => Sum.inr.inj (e.injective hh)) (fun _ _ hh => congrArg Prod.snd hh)
    exact ⟨e.trans σ,hσ⟩
  exact ⟨⟨π, fun i => (h i).choose, fun i => (h i).choose_spec⟩,rfl⟩

theorem tip_size (n : ℕ) : Fintype.card (Tip n) = n+2 := by simp [Tip]
theorem branch_size (n : ℕ) : Fintype.card (Branch n) = 2*n+3 := by
  simp [Branch,Stem,Tip]
  omega
theorem leaf_size : Fintype.card (Leaf d b n) = d*b*(n+2) := by
  rw [Fintype.card_prod,arm_size,tip_size]
theorem vertex_size (hn : n+2 = 2*d) : Fintype.card (Vertex d b n) = 1+d*b*(4*d+1) := by
  rw [Fintype.card_sum,Fintype.card_option,Fintype.card_prod,arm_size,branch_size,hub_size]
  rw [show 2*n+3 = 2*d*2-1 by omega]
  have ha : 2*d*2-1+2 = 4*d+1 := by omega
  rw [← ha]
  ring

def leafId (x : Leaf d b n) : Old d b n := (x.1, .inr x.2)
def root : Vertex d b n := .inl none
def node (o : Old d b n) : Vertex d b n := .inl (some o)
def terminal (x : Leaf d b n) : Vertex d b n := node (leafId x)
def center (g : Hub d b) : Vertex d b n := .inr g
def sp (i : Arm d b) (j : Stem n) : Old d b n := (i, .inl j)
def up (i : Arm d b) (j : Stem n) : Vertex d b n :=
  if h : j.val = 0 then root else node (sp i ⟨j.val-1, by omega⟩)
def atPos : Tip n → Stem n
  | .inl j => j.castSucc
  | .inr _ => Fin.last n
def parent (o : Old d b n) : Vertex d b n :=
  match o.2 with
  | .inl j => up o.1 j
  | .inr z => node (sp o.1 (atPos z))

namespace Diagram
variable (g : Diagram d b n)
def supplier (x : Leaf d b n) := hubOf g.π x.1 (g.order x.1.1 x.2)
def contact (G : Hub d b) (a : Rail d) : Leaf d b n :=
  (whereAt g.π G a,(g.order a).symm G.1)

@[simp] theorem rail (G : Hub d b) (a : Rail d) : (g.contact G a).1.1 = a := rfl
@[simp] theorem supply (G : Hub d b) (a : Rail d) : g.supplier (g.contact G a) = G := by
  unfold supplier
  rw [rail]
  simp only [contact, Equiv.apply_symm_apply,hub_where]
@[simp] theorem located (x : Leaf d b n) : g.contact (g.supplier x) x.1.1 = x := by
  unfold contact supplier
  rw [where_hub]
  exact Prod.ext rfl ((g.order x.1.1).symm_apply_apply _)
theorem distinct_rail (x : Leaf d b n) (hd : 2 ≤ d) :
    ∃ y, g.supplier y = g.supplier x ∧ y.1.1 ≠ x.1.1 := by
  let a : Rail d := ⟨0,by omega⟩
  let a' : Rail d := ⟨1,by omega⟩
  by_cases h : a = x.1.1
  · exact ⟨_,g.supply _ a',by rw [rail, ← h];exact fun he => (show 1 ≠ 0 by decide) (congrArg Fin.val he)⟩
  exact ⟨_,g.supply _ a,h⟩

def graph : Research.PhysicalGraph (Vertex d b n) (Edge d b n) where
  ends := Sum.elim (fun e => (node e, parent e)) (fun x => (terminal x, center (g.supplier x)))

def requested (u v : Vertex d b n) := ∃ x y, u = terminal x ∧ v = terminal y ∧
    g.supplier x = g.supplier y

end Diagram

def kept (R : Finset (Old d b n)) (A : Finset (Leaf d b n)) :
    Research.EdgeSet (Edge d b n) :=
  Sum.elim (fun e => decide (e ∉ R)) (fun x => decide (x ∈ A))
@[simp] theorem kept_old {R : Finset (Old d b n)} {A : Finset (Leaf d b n)} {e : Old d b n} :
    kept R A (.inl e) = true ↔ e ∉ R := decide_eq_true_iff
@[simp] theorem kept_new {R : Finset (Old d b n)} {A : Finset (Leaf d b n)} {x : Leaf d b n} :
    kept R A (.inr x) = true ↔ x ∈ A := decide_eq_true_iff

theorem from_edges (P : Research.EdgeSet (Edge d b n)) :
    ∃ R A, kept R A = P := by
  refine ⟨univ.filter fun e => P (.inl e) = false,univ.filter fun x => P (.inr x),?_⟩
  funext e
  apply Bool.eq_iff_iff.mpr
  cases e <;> simp

abbrev Required (D : Diagram d b n) (R : Finset (Old d b n)) (A : Finset (Leaf d b n)) :=
  D.graph.Feasible (kept R A) D.requested

end
end Exchange
