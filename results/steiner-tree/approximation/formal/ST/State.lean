import ST.Project
/-! A state is a finite set of projected records. Different records
are allowed to share physical edges only. -/
namespace ST
open KSum Physical

namespace Structure
variable {V E : Type} [DecidableEq V] [DecidableEq E]
def edges (s : State V E) := s.biUnion Prod.fst
def opened (s : State V E) := s.biUnion fun a => a.2.1
def energy (s : State V E) : ℚ := ∑ a ∈ s, a.2.2.1
def bill (s : State V E) : ℚ := ∑ a ∈ s, a.2.2.2

def Sound (T : Finset V) (s : State V E) :=
  (∀ a∈s, ∀ b∈s, a=b ∨ Disjoint a.1 b.1) ∧
  (edges s).card = T.card-1 ∧ spans (pairs V) (edges s) T
end Structure

namespace Problem
open Structure
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
variable {Q : Type} [DecidableEq Q] [Fintype Q]

def offers (g : Problem V E) (x : Item Q) : State V E :=
  (Finset.univ.filter (g.allow x)).image (g.project x)

def listOffers (g : Problem V E) (items : List (Item Q)) : State V E :=
  items.foldr (fun x s => g.offers x ∪ s) ∅

noncomputable def menu (g : Problem V E) (Q : Type) [DecidableEq Q] [Fintype Q] :=
  g.listOffers (templates Q)

def Feasible (g : Problem V E) (Q : Type) [DecidableEq Q] [Fintype Q] (s : State V E) :=
  s ⊆ g.menu Q ∧ Sound g.terms s

variable {g : Problem V E} {s : State V E} {t : Atom V E}

theorem mem_list (l : List (Item Q)) :
    t ∈ g.listOffers l ↔ ∃ x ∈ l, ∃ f, g.allow x f ∧ g.project x f = t := by
  induction l with
  | nil => simp [listOffers]
  | cons y l ih =>
    rw [show g.listOffers (y::l) = g.offers y ∪ g.listOffers l by rfl,
      Finset.mem_union,ih]
    simp [offers]

theorem mem_menu : t∈g.menu Q ↔ ∃ (x : Item Q) (f : Q → V), g.Attached x f ∧ g.project x f=t := by
  rw [menu,mem_list]
  simp only [mem_templates]
  exact ⟨fun ⟨x,h,f,k,z⟩ => ⟨x,f,⟨h,k⟩,z⟩,fun ⟨x,f,k,z⟩ => ⟨x,k.ok,f,k.accepts,z⟩⟩

theorem Attached.offered {x : Item Q} {f : Q → V} (h : g.Attached x f) :
    g.project x f ∈ g.menu Q := mem_menu.mpr ⟨x,f,h,rfl⟩

theorem Feasible.inside (h : g.Feasible Q s) : KSum.inside (edges s) g.terms := by
  intro x hx
  obtain ⟨y,hy,xy⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨t,f,ht,rfl⟩ := mem_menu.mp (h.1 hy)
  exact ht.en x xy

theorem Feasible.tree (h : g.Feasible Q s) (nt : g.terms.Nonempty) :
    Forest (pairs V) (edges s) := (spans_rank (G:=pairs V) nt h.inside h.2.2.1).mpr h.2.2.2

theorem Feasible.separate (h : g.Feasible Q s) {a b : Atom V E}
    (u : a ∈ s) (v : b ∈ s) (ne : a≠b) : Disjoint a.1 b.1 :=
  (h.2.1 a u b v).resolve_left ne

theorem charges (h : t ∈ g.menu Q) (good : g.Good) :
    0 ≤ (t.2.2.2:ℝ) ∧ (t.2.2.2:ℝ) ≤ (t.2.2.1:ℝ) ∧
    Physical.bill g.price t.2.1 ≤ (t.2.2.2:ℝ) := by
  obtain ⟨x,f,p,rfl⟩ := mem_menu.mp h
  exact ⟨(p.values good).1,(p.values good).2,p.paid good⟩

theorem Feasible.real (h : g.Feasible Q s) (good : g.Good) :
    Physical.bill g.price (opened s) ≤ (Structure.bill s:ℝ) ∧
      (Structure.bill s:ℝ) ≤ (energy s:ℝ) ∧ 0 ≤ (Structure.bill s:ℝ) := by
  rw [Structure.bill,energy,Rat.cast_sum,Rat.cast_sum]
  exact ⟨(bill_many good.nonneg ..).trans (Finset.sum_le_sum fun _ k =>
    (charges (h.1 k) good).2.2), Finset.sum_le_sum (fun _ k => (charges (h.1 k) good).2.1),
    Finset.sum_nonneg (fun _ k => (charges (h.1 k) good).1)⟩

theorem Feasible.spans (h : g.Feasible Q s) (good : g.Good) :
    KSum.spans g.graph (opened s) g.terms := by
  intro a ha b hb
  apply lift_witness_reach g.graph (pairs V) _ (h.2.2.2 a ha b hb)
  intro i hi
  obtain ⟨y,hy,iy⟩ := Finset.mem_biUnion.mp hi
  have sub : y.2.1 ⊆ opened s := Finset.subset_biUnion_of_mem (fun x => x.2.1) hy
  obtain ⟨t,f,ht,rfl⟩ := mem_menu.mp (h.1 hy)
  exact reach_mono _ sub (ht.use good i iy)

end Problem
end ST
