import DD.Subproblem
import DD.Scale.Engine
/-! Explicit column indices have bounded cardinality even outside the
active list. Thus dense price and row tables never require the power
set of all vertices as their domain. -/
namespace DD.Column
open KSum Physical Normalize Finset Price Groups
variable {V E : Type}

abbrev Id (V : Type) (k : ℕ) := {S : Finset V // S.card ≤ k}

def cap (k : ℕ) (S : Finset V) : Id V k :=
  if h : S.card ≤ k then ⟨S,h⟩ else ⟨∅,by simp⟩

theorem cap_get (k : ℕ) (S : Finset V) (b : S.card ≤ k) : (cap k S).val = S := by
  rw [cap,dite_eq_left b]
theorem cap_inverse (k : ℕ) (j : Id V k) : cap k j.val = j :=
  Subtype.ext (cap_get k _ j.property)

def singleton (k : ℕ) (v : V) := cap k ({v}:Finset V)

variable [DecidableEq V] [DecidableEq E]
def ids (k : ℕ) (U : List V) := (Menu.groups U k).map (cap k)
def cover (k : ℕ) (vs : List V) := (Menu.words vs k).map (cap k)

omit [DecidableEq E] in
theorem all (k : ℕ) (vs : List V) (p : ∀ i, i ∈ vs) : ∀ j : Id V k, j ∈ cover k vs := by
  intro j
  exact List.mem_map.mpr ⟨j.val,Menu.words_all (fun i _ => List.mem_toFinset.mpr (p i))
    j.property,cap_inverse ..⟩

omit [DecidableEq E] in
theorem exact_id (k : ℕ) (U : List V) (j : Id V k) :
    j ∈ ids k U ↔ j.val ∈ Menu.groups U k := by
  constructor
  · intro m
    obtain ⟨S,h,rfl⟩ := List.mem_map.mp m
    rw [cap_get k S (Menu.groups_iff.mp h).2.2];exact h
  · exact fun m => List.mem_map.mpr ⟨j.val,m,cap_inverse k j⟩

omit [DecidableEq E] in
theorem complete {k : ℕ} (v : 1 ≤ k) (U : List V) :
    LLP.Complete Subtype.val U (ids k U) k (singleton k) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · exact fun j x => (Menu.groups_iff.mp ((exact_id ..).mp (List.mem_toFinset.mp x))).1
  · exact fun j _ => j.property
  · intro x e
    have h : ({x}:Finset V) ∈ Menu.groups U k := Menu.groups_iff.mpr
      ⟨singleton_subset_iff.mpr e,singleton_nonempty _,by simpa using v⟩
    exact ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,h,rfl⟩),cap_get k _ (Menu.groups_iff.mp h).2.2⟩
  · exact fun S sub h l => ⟨cap k S,List.mem_map.mpr ⟨S,
      Menu.groups_iff.mpr ⟨sub,h,l⟩,rfl⟩,cap_get k _ l⟩
  · exact fun j e => (Menu.groups_iff.mp ((exact_id ..).mp e)).2.1

def run (k : ℕ) (G : Network V E) (w : E → ℚ) (vs : List V) (es : List E) (U : List V) (r : V) :=
  LLP.entry Subtype.val U (ids k U) (singleton k) w
    (fun j => Menu.offer G w vs es r k j.val)

def request (ρ : ℕ) : Scale.Engine V E :=
  Scale.choose (run (Subproblem.k (Subproblem.lengthLimit ρ)))

set_option maxHeartbeats 800000 in
theorem performance (estimate : Twig.Comparison) {ρ : ℕ} (z : 0 < ρ) :
    Scale.Good (request (V:=V) (E:=E) ρ) ρ (beta+η) := by
  intro G w vs es S r a ve ee pos ap reach apart Q sq
  let l := Subproblem.lengthLimit ρ
  let k := Subproblem.k l
  let U := Scale.filtered S r
  have u : insert r U.toFinset = insert r S.toFinset := (Scale.remaining ..).1
  have un : r ∉ U.toFinset := (Scale.remaining ..).2
  have ll : 2 ≤ l := by unfold l Subproblem.lengthLimit;omega
  have m := complete (k:=k) (by unfold k Subproblem.k;omega) U
  dsimp only
  rw [request,Scale.choose]
  split
  · rename_i e
    have tmp : U = [] := List.isEmpty_iff.mp e
    have single : insert r S.toFinset = {r} := by rw [←u,tmp];simp
    rw [single]
    refine ⟨Scale.alone G r,?_⟩
    rw [bill,sum_empty]
    exact mul_nonneg (add_nonneg beta_pos.le (by norm_num [η])) (Scale.price_nn (Scale.nn pos) _)
  · rename_i e
    have ne : U.toFinset.Nonempty := by
      have v : U ≠ [] := mt List.isEmpty_iff.mpr e
      obtain ⟨x,xm⟩ := List.exists_mem_of_ne_nil U v
      exact ⟨x,List.mem_toFinset.mpr xm⟩
    let R := a/2
    have eq : (l:ℝ) * (2/3*η*R) = ρ*a := by
      unfold l R Subproblem.lengthLimit η;push_cast;ring
    have bound : ∀ v, Route G (Scale.fee w) r v (l*(2/3*η*R)) := by
      rw [eq]
      exact reach
    have sep : Apart G (Scale.fee w) (insert r U.toFinset) R := by
      rw [u]
      intro x hx y hy ne t step
      obtain ⟨A,h,p⟩ := step
      have g : a ≤ bill (Scale.fee w) A := le_of_not_gt fun z => ne (apart x hx y hy A h z)
      unfold R;linarith
    rw [←u] at sq ⊢
    have rn : 0 ≤ R := div_nonneg ap.le (by norm_num)
    have result := Groups.subproblem (H:=G) (I:=Id V k) (w:=w) (l:=l) (R:=R) (d:=2/3*η*R)
      (U:=U) (ids:=ids k U) (r:=r) (B:=Q) (G:=Subtype.val) (single:=singleton k)
      (pay:=fun j => Menu.offer G w vs es r k j.val)
      estimate m ll ne un pos (fun i hi _ sub => Menu.offer_feasible ve ee pos
        (m.size _ hi) sub (m.contained i hi) sq)
      (mul_nonneg (by norm_num [η] : 0 ≤ (2:ℝ)/3*η) rn) rn le_rfl bound sep sq
    exact result
end DD.Column
