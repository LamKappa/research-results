import RP.SF165.Stop.Winners
import RP.SF165.Stop.Survival
import RP.SF165.Stop.Last
import RP.SF165.Stop.Census

/-! Winners use the original prizes and a fixed order. The raised
prizes affect which cuts remain visible. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split R67.Net
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B X Y : Finset V} {x y z r v : V} {e i j : I}
    {p q d : V → ℚ} {w c : I → ℚ} {b t u : ℚ}

namespace Scan
variable {a : Scan V I} {n m : ℕ}

variable {f : Preference V}

def occupied (a : Scan V I) (f : Preference V) (n : ℕ) :=
  f.winners a.side (a.cuts n) (a.active n)

def shape (a : Scan V I) (n : ℕ) := nodes a.side (a.cuts n) (a.shown n)
def vacancy (a : Scan V I) (f : Preference V) (n : ℕ) :=
  faint (a.shape n) (a.occupied f n)
def leaf (a : Scan V I) (f : Preference V) (x : V) (n : ℕ) :=
  x ∈ a.occupied f n ∧ sons (a.shape n) (pos (a.shape n) x) = ∅

def credit (a : Scan V I) (f : Preference V) (x : V) :=
  a.mesh.last fun n => x ∈ a.occupied f n
def lastLeaf (a : Scan V I) (f : Preference V) (x : V) :=
  a.mesh.last (a.leaf f x)

theorem first_segment (hf : f.ordered a.p a.names) (hm : m ≤ n) :
    a.occupied f n ⊆ a.occupied f m := by
  intro v hv
  obtain ⟨ha,hv'⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨active_monotone hm a ha,?_⟩
  intro u hu he
  rcases le_total (f.key u) (f.key v) with h|h
  · exact h
  obtain ⟨hx,ht⟩ := live_iff.mp ha
  obtain ⟨hy,_⟩ := live_iff.mp hu
  exact hv' u (live_iff.mpr ⟨hy,ht.trans_le (hf _ hx _ hy h)⟩) (he.sub (a.descending hm))

theorem credit_bounds (h : a.Sound) (f : Preference V) (hx : x ∈ a.names) :
    0 ≤ a.credit f x ∧ a.credit f x ≤ a.p x := by
  refine ⟨Mesh.last_nn ..,Mesh.last_le (h.prize _ hx).1 ?_⟩
  intro n _ hw
  exact (Mesh.crossing (h.base_grid _ hx).1).mp
    (live_iff.mp (f.sub _ _ _ hw)).2

theorem credit_at (hf : f.ordered a.p a.names) (hc : a.mesh.time n < a.credit f x) :
    x ∈ a.occupied f n := Mesh.last_paid (fun _ _ _ h hv => first_segment hf h hv) hc

theorem credit_exact (hf : f.ordered a.p a.names) (x : V) :
    a.mesh.duration (fun n => x ∈ a.occupied f n) = a.credit f x :=
  Mesh.first_segment (fun _ _ _ h hv => first_segment hf h hv)

theorem root_credit (h : a.Sound) (hf : f.ordered a.p a.names)
    (hb : f.best a.names a.root) : a.credit f a.root = a.p a.root := by
  refine le_antisymm (credit_bounds h f h.head).2 ?_
  rw [← credit_exact hf]
  exact (Mesh.duration_exact (h.base_grid _ h.head) (h.prize _ h.head).1).symm.trans_le
    (Mesh.duration_mono fun _ _ hp => hb.wins _ _ (live_sub _ _)
      (live_iff.mpr ⟨h.head,hp⟩))

theorem front (h : a.Sound) (hb : f.best a.names a.root) (hr : a.root ∈ a.active n) :
    Front a.side (a.cuts n) (a.shown n) (a.occupied f n) a.root := by
  refine ⟨h.nested.sub (live_sub _ _),(f.sub ..).trans (true_shown h n),
    hb.wins _ _ (live_sub _ _) hr,fun _ he => h.outside _ ((live_sub _ _) he),?_⟩
  intro i hi
  obtain ⟨x,hx,hm⟩ := (both (stable h _) hi).1
  obtain ⟨y,hy,hxy⟩ := f.represents a.side (a.cuts n) (a.active n) x hx
  exact ⟨y,hy,(hxy i hi).mp hm⟩

theorem leaf_le (a : Scan V I) (f : Preference V) (x : V) :
    a.lastLeaf f x ≤ a.credit f x := Mesh.last_mono fun _ _ h => h.1

theorem sum_credit (hf : f.ordered a.p a.names) :
    (∑ v ∈ a.names, a.credit f v) =
    a.mesh.area (fun n => ((a.occupied f n).card:ℚ)) := by
  rw [Mesh.area_count (g:=a.mesh) a.names (a.occupied f) (fun _ _ => (f.sub ..).trans (live_sub _ _))]
  exact sum_congr rfl fun _ _ => (credit_exact hf _).symm

end Scan

end
end R65.Stop.Cut
