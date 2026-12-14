import ST.Begin
import Steiner.Sets
/-! The algorithm tests all bounded replacements, including the
coordinated responses. Unaffected records are left in place. -/
namespace ST
open KSum BT

def little {A : Type} [DecidableEq A] (s : Finset A) : ℕ → Finset (Finset A)
  | 0 => {∅}
  | n+1 => insert ∅ (s.biUnion fun x => (little s n).image (insert x))

theorem little_spec {A : Type} [DecidableEq A] {s t : Finset A} {n} :
    t ∈ little s n ↔ t ⊆ s ∧ t.card ≤ n := by
  induction n generalizing t with
  | zero => simp [little];grind
  | succ n ih =>
    rw [little,Finset.mem_insert]
    constructor
    · rintro (rfl|h)
      · simp
      obtain ⟨x,hx,z⟩ := Finset.mem_biUnion.mp h
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp z
      obtain ⟨sub,k⟩ := ih.mp hv
      exact ⟨Finset.insert_subset hx sub,(Finset.card_insert_le ..).trans (by omega)⟩
    rintro ⟨a,b⟩
    rcases t.eq_empty_or_nonempty with h|⟨x,hx⟩
    · exact Or.inl h
    have c := Finset.card_erase_add_one hx
    exact Or.inr (Finset.mem_biUnion.mpr ⟨x,a hx,Finset.mem_image.mpr
      ⟨t.erase x,ih.mpr ⟨(Finset.erase_subset ..).trans a,by omega⟩,Finset.insert_erase hx⟩⟩)

namespace Structure
variable {V E : Type} [DecidableEq V] [DecidableEq E]
def neighbors (menu s : State V E) (n : ℕ) :=
  (little s n).biUnion fun r => (little menu (n+1)).image (fun a => (s \ r) ∪ a)

theorem mem_neighbors {menu s t : State V E} {n} :
    t ∈ neighbors menu s n ↔
    ∃ r ⊆ s, r.card ≤ n ∧ ∃ a ⊆ menu, a.card ≤ n+1 ∧ (s \ r) ∪ a = t := by
  simp only [neighbors,Finset.mem_biUnion,Finset.mem_image,little_spec,
    and_assoc]

theorem neighbors_sub {menu s t : State V E} {n} (a : s⊆menu) (h : t ∈ neighbors menu s n) :
    t⊆menu := by
  obtain ⟨r,_,_,b,hb,_,rfl⟩ := mem_neighbors.mp h
  exact Finset.union_subset (Finset.sdiff_subset.trans a) hb

def fee (T : Finset V) (s : State V E) : ℚ :=
  bill s / 1000000 / (↑(T.card-1:ℕ):ℚ)

variable [Enc V]
def check (T : Finset V) (s : State V E) : Bool :=
  decide (∀ a∈s, ∀ b∈s, a=b ∨ Disjoint a.1 b.1) &&
    decide ((edges s).card = T.card-1) &&
    decide (Decode.count (pairs V) T (canonical (edges s)) = 1)

theorem check_spec {T : Finset V} (nt : T.Nonempty) (s : State V E) :
    check T s ↔ Sound T s := by
  simp only [check,Sound,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  rw [←Decode.quota_iff,canonical_toFinset,quota_one nt]
end Structure

namespace Problem
open Structure
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Enc V] [Enc E]

noncomputable def candidates (g : Problem V E) (Q : Type) [DecidableEq Q] [Fintype Q]
    (s : State V E) :=
  (neighbors (g.menu Q) s (Fintype.card Q)).filter fun t => check g.terms t

noncomputable def best (g : Problem V E) (Q : Type) [DecidableEq Q] [Fintype Q]
    (s : State V E) :=
  Best.choose energy s (canonical (g.candidates Q s))

def Halt (g : Problem V E) (Q : Type) [DecidableEq Q] [Fintype Q] (s : State V E) :=
  energy s - energy (g.best Q s) ≤ fee g.terms s

noncomputable def step (g : Problem V E) (Q : Type) [DecidableEq Q] [Fintype Q]
    (s : State V E) :=
  let y := g.best Q s
  if energy s - energy y ≤ fee g.terms s then s else y

noncomputable def iterate (g : Problem V E) (Q : Type) [DecidableEq Q] [Fintype Q] :
    ℕ → State V E
  | 0 => g.initial ∩ g.menu Q
  | n+1 => g.step Q (g.iterate Q n)

def fuel (g : Problem V E) := 2000000*(g.terms.card-1)

noncomputable def result (g : Problem V E) (Q : Type) [DecidableEq Q] [Fintype Q] :=
  g.iterate Q g.fuel

variable {Q : Type} [DecidableEq Q] [Fintype Q] {s t : State V E} {g : Problem V E}

theorem best_spec (g : Problem V E) (Q : Type) [DecidableEq Q] [Fintype Q] (s : State V E) :
    (g.best Q s = s ∨ g.best Q s ∈ g.candidates Q s) ∧
      ∀ t∈g.candidates Q s, energy (g.best Q s) ≤ energy t := by
  have h := Best.choose_spec energy s (canonical (g.candidates Q s))
  exact ⟨h.1.imp_right mem_canonical.mp,fun _ k => h.2.2 _ (mem_canonical.mpr k)⟩

theorem step_spec (g : Problem V E) (Q : Type) [DecidableEq Q] [Fintype Q] (s : State V E) :
    g.step Q s = s ∨ g.step Q s ∈ g.candidates Q s := by
  rw [step]
  split
  · exact .inl rfl
  exact (g.best_spec Q s).1

theorem iterate_sub (g : Problem V E) (Q : Type) [DecidableEq Q] [Fintype Q] (n : ℕ) :
    g.iterate Q n ⊆ g.menu Q := by
  induction n with
  | zero => exact Finset.inter_subset_right
  | succ n ih =>
    rw [iterate]
    rcases g.step_spec Q (g.iterate Q n) with e | h
    · rwa [e]
    exact neighbors_sub ih (Finset.mem_filter.mp h).1

theorem Feasible.forward (nt : g.terms.Nonempty) (h : g.Feasible Q s) :
    g.Feasible Q (g.step Q s) := by
  rcases g.step_spec Q s with e|p
  · rwa [e]
  obtain ⟨y,k⟩ := Finset.mem_filter.mp p
  exact ⟨neighbors_sub h.1 y,(check_spec nt _).mp k⟩

theorem Halt.closed (h : g.Halt Q s) (nt : g.terms.Nonempty)
    (near : t ∈ neighbors (g.menu Q) s (Fintype.card Q)) (valid : Sound g.terms t) :
    (energy s : ℝ) - (energy t : ℝ) ≤ tolerance (Structure.bill s) (g.terms.card-1) := by
  have d : energy s - energy t ≤ fee g.terms s :=
    (sub_le_sub_left ((g.best_spec Q s).2 t
      (Finset.mem_filter.mpr ⟨near,(check_spec nt _).mpr valid⟩)) _).trans h
  have u : ((energy s - energy t:ℚ):ℝ) ≤ (fee g.terms s:ℝ) := by exact_mod_cast d
  simpa only [fee,tolerance,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using u
end Problem
end ST
