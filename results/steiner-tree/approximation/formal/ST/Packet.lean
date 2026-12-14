import ST.Partial
import ST.Pivot
/-! A component has named witnesses (I), separately priced edge copies
(R), and simultaneous local transactions (M). Endpoint names are V.
The ordinary-use relation is the exclusive-or of two terminal bits. -/
namespace ST
open KSum Physical
open Deal

structure LiveSet (V I : Type) where
  used : Finset I
  net : Network V I

structure Sheet (V R : Type) where
  rows : Finset R
  ink : R → V → Bool

inductive Role where
  | a | b | c | e
  deriving DecidableEq, Repr

def roles : Finset Role := {.a,.b,.c,.e}

theorem all_roles (r : Role) : r ∈ roles := by cases r <;> decide

structure Mode (I R : Type) where
  id : Role → I
  guard : Finset I
  d : ℕ
  area : Finset R
  lane : R → Lane
  floor : R → ℕ

structure Family (I R M : Type) where
  live : Finset M
  spec : M → Mode I R

variable {V I R M : Type}

def uses (s : Sheet V R) (g : LiveSet V I) (r : R) (i : I) : Prop :=
  s.ink r (g.net.ends i).1 ≠ s.ink r (g.net.ends i).2

instance (s : Sheet V R) (g : LiveSet V I) (r : R) (i : I) : Decidable (uses s g r i) :=
  by unfold uses;infer_instance

def users (s : Sheet V R) (g : LiveSet V I) (r : R) : Finset I :=
  g.used.filter (uses s g r)

theorem users_sub (s : Sheet V R) (g : LiveSet V I) (r : R) : users s g r ⊆ g.used :=
  Finset.filter_subset .. 

@[simp] theorem mem_users {s : Sheet V R} {g : LiveSet V I} {r : R} {i : I} :
    i ∈ users s g r ↔ i ∈ g.used ∧ uses s g r i := Finset.mem_filter

def pop (s : Sheet V R) (g : LiveSet V I) (r : R) := (users s g r).card

variable [DecidableEq I]
namespace Mode
variable (u : Mode I R)

def keys := roles.image u.id
def triple : Triple I := ⟨u.id .a,u.id .c,u.id .e⟩
def privateKeys := u.triple.support

theorem key (r) : u.id r ∈ u.keys :=
  Finset.mem_image.mpr ⟨r,all_roles r,rfl⟩

theorem private_sub : u.privateKeys ⊆ u.keys := by
  intro i hi
  simp only [privateKeys,triple,Triple.support,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl <;> exact u.key _

theorem a_private : u.id .a ∈ u.privateKeys := by simp [privateKeys,triple,Triple.support]
theorem c_private : u.id .c ∈ u.privateKeys := by simp [privateKeys,triple,Triple.support]
theorem e_private : u.id .e ∈ u.privateKeys := by simp [privateKeys,triple,Triple.support]

def y (g : LiveSet V I) : V := (g.net.ends (u.id .a)).1
def z (g : LiveSet V I) : V := (g.net.ends (u.id .a)).2
def away (g : LiveSet V I) : V := (g.net.ends (u.id .b)).1
def x (g : LiveSet V I) : V := (g.net.ends (u.id .c)).2
def tip (g : LiveSet V I) : V := (g.net.ends (u.id .e)).2

def flags (D : Finset I) : Flags :=
  ⟨decide (u.id .a ∈ D),decide (u.id .b ∈ D),decide (u.id .c ∈ D),decide (u.id .e ∈ D)⟩

def Mask (j : Lane) (w : V → Bool) (g : LiveSet V I) (u : Mode I R) : Prop :=
  w (u.y g) = decide (j=.p ∨ j=.l) ∧
  w (u.z g) = decide (j=.q ∨ j=.r) ∧
  w (u.x g) = decide (j=.p ∨ j=.x) ∧
  w (u.away g) = false ∧
  (u.id .e ∈ g.used → w (u.tip g) = decide (j=.q ∨ j=.u)) ∧
  ((j=.r ∨ j=.u) → u.id .e ∈ g.used)

structure Shape (g : LiveSet V I) (u : Mode I R) : Prop where
  unique : Function.Injective u.id
  a : u.id .a ∈ g.used
  b : u.id .b ∈ g.used
  c : u.id .c ∈ g.used
  by_ : (g.net.ends (u.id .b)).2 = u.y g
  cy : (g.net.ends (u.id .c)).1 = u.y g
  ez : u.id .e ∈ g.used → (g.net.ends (u.id .e)).1 = u.z g

structure Valid (s : Sheet V R) (g : LiveSet V I) (u : Mode I R) : Prop extends Shape g u where
  area : u.area ⊆ s.rows
  data : ∀ r ∈ u.area, Mask (u.lane r) (s.ink r) g u
  far : ∀ r ∈ s.rows, r ∉ u.area →
    ∀ i ∈ u.privateKeys, i ∈ g.used → ¬ uses s g r i
  head : ∀ r ∈ u.area, (u.lane r = .p ∨ u.lane r = .q) → users s g r ⊆ u.keys
  guard : ∀ i ∈ u.guard, ∃ r ∈ u.area, i ∈ users s g r
  fee : 3 + u.guard.card ≤ u.d
  positive : ∀ r ∈ u.area, 1 ≤ u.floor r
  cover : ∀ r ∈ u.area, u.floor r ≤ ((users s g r) ∩ (u.keys ∪ u.guard)).card

theorem Valid.guard_sub {u : Mode I R} {s : Sheet V R} {g : LiveSet V I}
    (ok : Valid s g u) : u.guard ⊆ g.used := by
  intro i hi
  obtain ⟨r,_,hr⟩ := ok.guard i hi
  exact users_sub s g r hr

noncomputable def entries (s : Sheet V R) (g : LiveSet V I) (c : R → ℝ) : Book :=
  many u.area c fun r => (u.lane r).record u.d (pop s g r) (u.floor r)

noncomputable def cutback (s : Sheet V R) (g : LiveSet V I) (c : R → ℝ) :=
  f u.d (u.entries s g c)
end Mode

structure Valid (s : Sheet V R) (g : LiveSet V I) (m : Family I R M) : Prop where
  mode : ∀ k ∈ m.live, Mode.Valid s g (m.spec k)
  separate : ∀ k ∈ m.live, ∀ l ∈ m.live, k ≠ l →
    Disjoint (m.spec k).keys (m.spec l).keys
  apart : ∀ k ∈ m.live, ∀ l ∈ m.live, k ≠ l →
    ∀ r ∈ (m.spec k).area, r ∉ (m.spec l).area

end ST
