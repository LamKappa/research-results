import ST.Catalog
/-! Projection to physical data. The two rational fields are potential
and billed price, respectively. Only these projected records are
carried by a local-search state. -/
namespace ST
open KSum Physical

abbrev Atom (V E : Type) := Finset (V × V) × Finset E × ℚ × ℚ
abbrev State (V E : Type) := Finset (Atom V E)

structure Problem (V E : Type) where
  graph : Network V E
  es : List E
  cost : E → ℚ
  ts : List V

namespace Problem
variable {Q V E : Type} [DecidableEq V]
def terms (g : Problem V E) := g.ts.toFinset
noncomputable def price (g : Problem V E) := fun e => (g.cost e : ℝ)

structure Good (g : Problem V E) : Prop where
  nn : ∀ e, 0 ≤ g.cost e
  all : ∀ e, e∈g.es

def available (g : Problem V E) (a : V × V) : Bool :=
  (Distance.shortest g.graph g.es g.cost a.1 a.2).isSome

def path (g : Problem V E) (a : V × V) := Init.quote g.graph g.es g.cost a

def length (g : Problem V E) (a : V × V) := (g.path a).1
def route (g : Problem V E) [DecidableEq E] (a : V × V) := (g.path a).2.toFinset

def embed (f : Q → V) (a : Q × Q) := (f a.1,f a.2)
def link (x : Item Q) (f : Q → V) (i : Q) := embed f (x.current.net.ends i)
def row (x : Item Q) (f : Q → V) (i : Q) := embed f (x.physical.ends i)
def vertices (x : Item Q) (f : Q → V) := x.ports.image f
def links (x : Item Q) (f : Q → V) := x.current.used.image (link x f)
def costs (g : Problem V E) (x : Item Q) (f : Q → V) := fun i => g.length (row x f i)

variable [DecidableEq Q] [DecidableEq E]

def paths (g : Problem V E) (x : Item Q) (f : Q → V) :=
  (activeRows x.sheet x.current).biUnion (fun i => g.route (row x f i))

def project (g : Problem V E) (x : Item Q) (f : Q → V) : Atom V E :=
  (links x f,g.paths x f,x.rating (g.costs x f),x.pay (g.costs x f))

def allow (g : Problem V E) (x : Item Q) (f : Q → V) : Prop :=
  vertices x f ⊆ g.terms ∧ (links x f).card=x.current.used.card ∧
    ∀ i∈x.sheet.rows, g.available (row x f i)

instance (g : Problem V E) (x : Item Q) (f : Q → V) : Decidable (allow g x f) :=
  by unfold allow;infer_instance

variable {g : Problem V E} {x : Item Q} {f : Q → V}
omit [DecidableEq Q] [DecidableEq V] [DecidableEq E] in
theorem Good.nonneg (h : g.Good) (e : E) : 0≤g.price e := Rat.cast_nonneg.mpr (h.nn _)

omit [DecidableEq Q] in
theorem Good.routes (h : g.Good) (a : V×V) (v : g.available a) :
    Reach g.graph (g.route a) a.1 a.2 ∧ bill g.price (g.route a) ≤ (g.length a:ℝ) := by
  obtain ⟨q,e⟩ := Option.isSome_iff_exists.mp v
  unfold price;simpa only [route,length,path,Init.quote,e,Option.getD_some] using Distance.shortest_sound h.nn e

omit [DecidableEq Q] in
theorem Good.distance (h : g.Good) {a b : V} {z : ℝ}
    (k : Normalize.Route g.graph g.price a b z) :
    g.available (a,b) ∧ (g.length (a,b):ℝ) ≤ z := by
  obtain ⟨F,hf,le⟩ := k
  obtain ⟨y,r,u⟩ := Distance.shortest_complete h.nn h.all hf
  simp only [available,length,path,Init.quote,r,Option.isSome_some,Option.getD_some,true_and]
  exact u.trans le

omit [DecidableEq Q] in
theorem Good.len_nn (h : g.Good) (a : V×V) : 0≤g.length a := by
  cases e : Distance.shortest g.graph g.es g.cost a.1 a.2 with
  | none => simp [length,path,Init.quote,e]
  | some q =>
    have hz := (h.routes a (by simp [available,e])).2
    exact Rat.cast_nonneg.mp ((Finset.sum_nonneg (fun i _ => h.nonneg i)).trans hz)

structure Attached (g : Problem V E) (x : Item Q) (f : Q → V) : Prop where
  ok : x.OK
  accepts : g.allow x f

namespace Attached
variable (h : g.Attached x f)
include h

omit [DecidableEq E] in
theorem en : inside (links x f) g.terms := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  have t := h.ok.internal i hi
  exact ⟨h.accepts.1 (Finset.mem_image_of_mem _ t.1),h.accepts.1 (Finset.mem_image_of_mem _ t.2)⟩

omit [DecidableEq E] in
theorem inj : Set.InjOn (link x f) ↑x.current.used :=
  Finset.card_image_iff.mp h.accepts.2.1

theorem values (p : g.Good) :
    0 ≤ ((g.project x f).2.2.2:ℝ) ∧ ((g.project x f).2.2.2:ℝ) ≤ ((g.project x f).2.2.1:ℝ) :=
  x.pays h.ok (fun _ => p.len_nn _)

end Attached
end Problem

theorem route_map {A B I E : Type} [DecidableEq I] [DecidableEq E]
    {G : Network A I} {H : Network B E} {S : Finset I} {P : Finset E} (f : A → B)
    (paid : ∀ i∈S, Reach H P (f (G.ends i).1) (f (G.ends i).2))
    {a b} (h : Reach G S a b) : Reach H P (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨i,hi,e⟩ := step
    have p := paid i (by simpa [active] using hi)
    rcases e with h|h <;> rw [h] at p
    · exact ih.trans p
    exact ih.trans (rev p)

theorem bill_many {E A : Type} [DecidableEq E] {c : E → ℝ}
    (nonneg : ∀ e, 0 ≤ c e) (S : Finset A) (f : A → Finset E) :
    bill c (S.biUnion f) ≤ ∑ i∈S, bill c (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [bill]
  | @insert a s h ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert h]
    exact (bill_union_le _ _ _ nonneg).trans (add_le_add_right ih _)

namespace Problem
variable {Q V E : Type} [DecidableEq V] [DecidableEq Q] [DecidableEq E]
    {g : Problem V E} {x : Item Q} {f : Q → V}

theorem Attached.use (h : g.Attached x f) (good : g.Good) :
    routed g.graph (links x f) (fun _ => g.paths x f) := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  have p := h.ok.paths.actual h.ok.internal i hi
  refine route_map f ?_ p
  intro r hr
  have y := (good.routes _ (h.accepts.2.2 _ (active_sub _ _ hr))).1
  exact reach_mono _ (Finset.subset_biUnion_of_mem (fun i => g.route (row x f i)) hr) y

theorem Attached.paid (h : g.Attached x f) (good : g.Good) :
    bill g.price (g.paths x f) ≤ (x.pay (g.costs x f):ℝ) := by
  rw [paths,Item.pay,Rat.cast_sum]
  apply (bill_many good.nonneg ..).trans
  exact Finset.sum_le_sum fun _ hr => (good.routes _ (h.accepts.2.2 _ (active_sub _ _ hr))).2

end Problem
end ST
