import ST.Response
/-! Disjoint named copies for all old records, even those with equal
physical paths or shared terminals. New links occupy a separate summand. -/
namespace ST
open KSum Deal Physical

structure Rack (A Q V : Type) where
  item : A → Item Q
  pos : A → Q → V

namespace Rack
variable {A Q V : Type}
abbrev Id (A Q V : Type) := (A × Q) ⊕ (V × V)
def own (a : A) (i : Q) : Id A Q V := .inl (a,i)
def new (j : V × V) : Id A Q V := .inr j

def network (r : Rack A Q V) : Network V (Id A Q V) :=
  ⟨fun z => match z with
    | .inl (a,i) => Problem.link (r.item a) (r.pos a) i
    | .inr j => j⟩

theorem own_inj (a : A) : Function.Injective (own (Q:=Q) (V:=V) a) := by
  intro x y e
  exact congrArg Prod.snd (Sum.inl.inj e)

theorem new_inj : Function.Injective (new (A:=A) (Q:=Q) (V:=V)) := Sum.inr_injective

variable [DecidableEq A] [DecidableEq Q] [DecidableEq V] [Fintype A]

def total (V : Type) [DecidableEq V] (F : A → Finset Q) : Finset (Id A Q V) :=
  Finset.univ.biUnion fun a => (F a).image (own a)
def fresh (A Q : Type) [DecidableEq A] [DecidableEq Q] (J : Finset (V×V)) :
    Finset (Id A Q V) := J.image new

def active (r : Rack A Q V) (a : A) := (r.item a).current.used
def live (r : Rack A Q V) : LiveSet V (Id A Q V) := ⟨total V r.active, r.network⟩
def tagMode (a : A) (m : Mode Q Q) : Mode (Id A Q V) Q :=
  ⟨fun x => own a (m.id x),m.guard.image (own a),m.d,m.area,m.lane,m.floor⟩
def group (r : Rack A Q V) : Family (Id A Q V) Q (A × Q) :=
  ⟨Finset.univ.biUnion (fun a => (r.item a).group.live.image (Prod.mk a)),
    fun z => tagMode z.1 ((r.item z.1).group.spec z.2)⟩

variable {r : Rack A Q V} {F X : A → Finset Q} {J : Finset (V×V)} {a : A} {i : Q}

@[simp] theorem mem_total : own (V:=V) a i ∈ total V F ↔ i∈F a := by
  simp [total,own]
@[simp] theorem mem_new {j : V × V} : new j ∉ total V F := by simp [total,new,own]
omit [Fintype A] in
@[simp] theorem own_old : own a i ∉ fresh A Q J := by simp [fresh,new,own]

@[simp] theorem live_mem : own a i ∈ r.live.used ↔ i∈(r.item a).current.used :=
  mem_total

@[simp] theorem group_mem :
    (a,i)∈r.group.live ↔ i∈(r.item a).group.live := by simp [group]

theorem sum_total (V : Type) [DecidableEq V] (F : A → Finset Q)
    (f : Id A Q V → ℝ) :
    (∑ j ∈ total V F, f j) = ∑ a, ∑ i∈F a, f (own a i) := by
  rw [total,Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_image (own_inj _).injOn
  intro a _ b _ n
  refine Finset.disjoint_left.mpr ?_
  intro i hx hy
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y,_,e⟩ := Finset.mem_image.mp hy
  exact n (congrArg Prod.fst (Sum.inl.inj e.symm))

theorem apart : Disjoint (total V F) (fresh A Q J) := by
  refine Finset.disjoint_right.mpr ?_
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  exact mem_new

theorem mem_local {j : Id A Q V} (h : j ∈ total V F) : ∃ a i, i ∈ F a ∧ own a i = j := by
  obtain ⟨a,_,h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h
  exact ⟨a,i,hi,e⟩

theorem lift_subset (h : ∀ a, F a ⊆ X a) : total V F ⊆ total V X := by
  intro i hi
  obtain ⟨a,x,hx,rfl⟩ := mem_local hi
  exact mem_total.mpr (h a hx)

theorem total_diff (V : Type) [DecidableEq V] (F X : A → Finset Q) :
    total V F \ total V X = total V (fun a => F a \ X a) := by
  ext j
  rcases j with ⟨a,i⟩|j
  · change own a i ∈ _ ↔ own a i ∈ _
    simp
  change new j ∈ _ ↔ new j ∈ _
  simp

theorem flags_eq (r : Rack A Q V) (F : A → Finset Q) (a : A) (m : Mode Q Q) :
    (tagMode (V:=V) a m).flags (r.live.used \ total V F) =
      m.flags ((r.item a).current.used \ F a) := by
  simp only [Mode.flags,tagMode,Finset.mem_sdiff,live_mem,mem_total]

theorem fresh_keys (r : Rack A Q V) (J : Finset (V×V)) (k : A × Q) :
    Disjoint (r.group.spec k).keys (fresh A Q J) := by
  apply Finset.disjoint_left.mpr
  intro i hi
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
  exact own_old
end Rack
end ST
