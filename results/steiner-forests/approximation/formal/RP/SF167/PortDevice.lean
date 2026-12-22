import RP.SF167.PortRegister
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical
variable {I J V : Type} [DecidableEq I] {m n : ℕ} {d e : J}
    {P M R l : List J} {f : J → Note I}


omit [DecidableEq I] in
theorem unique_guard (h : (l.map f).Pairwise fun a b => Disjoint a.keys b.keys)
    {w : Memory J m} (hs : ∀ k i, w k = some i → ∀ j ∈ l, Disjoint (f i).keys (f j).keys) :
    Guard f w l := by
  induction l generalizing w with
  | nil => exact .empty _
  | cons d l ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp h
    refine .cons (fun k i hi => hs k i hi _ (List.mem_cons_self)) (ih h2 ?_)
    intro k i he j hj
    unfold shift at he
    split at he
    · dsimp only at he
      split at he
      · obtain rfl := Option.some.inj he
        exact h1 _ (List.mem_map_of_mem hj)
      · exact hs _ _ he _ (List.mem_cons_of_mem _ hj)
    · exact hs _ _ he _ (List.mem_cons_of_mem _ hj)

structure Device (V I J : Type) where
  src : J → V
  dst : J → V
  info : J → Note I

inductive Path (D : Device V I J) : V → V → List J → Prop
  | stay (x : V) : Path D x x []
  | leg {x y : V} {d : J} {l : List J} (he : D.src d = x)
      (hr : Path D (D.dst d) y l) : Path D x y (d::l)

namespace Device
variable {D : Device V I J} {w : Memory J m} {x y z : V}

def fee (D : Device V I J) (l : List J) := price (l.map D.info)
def Valid (D : Device V I J) (w : Memory J m) (x y : V) (n : ℕ) (l : List J) :=
  Path D x y l ∧ Guard D.info w l ∧ l.length ≤ n

omit [DecidableEq I] in
theorem Valid.left (h : D.Valid w x y (n+1) (d::l)) :
    D.src d = x ∧ Accept D.info w d ∧ D.Valid (shift D.info d w) (D.dst d) y n l := by
  obtain ⟨h1,h2,h3⟩ := h
  cases h1 with
  | leg he hr =>
    cases h2 with
    | cons ho h => exact ⟨he,ho,hr,h,Nat.le_of_succ_le_succ h3⟩

omit [DecidableEq I] in
theorem Valid.right (he : D.src d = x) (ha : Accept D.info w d)
    (h : D.Valid (shift D.info d w) (D.dst d) y n l) :
    D.Valid w x y (n+1) (d::l) :=
  ⟨.leg he h.1,.cons ha h.2.1,Nat.succ_le_succ h.2.2⟩

def vacant (x y : V) : Finset (List J) := if x=y then {[]} else ∅

omit [DecidableEq I] in
theorem in_vacant : l ∈ vacant x y ↔ x=y ∧ l=[] := by
  by_cases h : x=y <;> simp [vacant,h]

omit [DecidableEq I] in
theorem Valid.zero (h : D.Valid w x y 0 l) : l ∈ vacant x y := by
  have hh := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h.2.2)
  obtain rfl := hh
  obtain ⟨h1,_,_⟩ := h
  cases h1
  exact in_vacant.mpr ⟨rfl,rfl⟩

omit [DecidableEq I] in
theorem vacant_valid (h : l ∈ vacant x y) : D.Valid w x y n l := by
  obtain ⟨rfl,rfl⟩ := in_vacant.mp h
  exact ⟨.stay _,.empty _,Nat.zero_le _⟩

variable [Fintype J]

def offer (D : Device V I J) (w : Memory J m) (x y : V)
    (F : V → V → Memory J m → Finset (List J)) :=
  vacant x y ∪ univ.biUnion fun i =>
    if D.src i=x ∧ Accept D.info w i then
       (F (D.dst i) y (shift D.info i w)).image (List.cons i)
    else ∅

def cheapest (D : Device V I J) (A : Finset (List J)) : Finset (List J) :=
  if h : A.Nonempty then {(exists_min_image A D.fee h).choose} else ∅

def routes (D : Device V I J) (m : ℕ) : ℕ → V → V → Memory J m → Finset (List J)
  | 0,x,y,_ => vacant x y
  | n+1,x,y,w => D.cheapest (D.offer w x y (routes D m n))

end Device

end
end R67.Parcel
