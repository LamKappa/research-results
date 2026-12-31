import RP.SF165.Public.Protection
import RP.SF165.Public.Chairs
namespace R65.Public
noncomputable section
open R67 R67.Net Finset QCode Tempo.Sweep
open scoped Classical
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  {g : Net V E D} {P Q I F : Finset E} {h : History E} {s t : ℚ}
  {w : E → ℚ} {x y z : V} {d e f : D} {S U B : Finset V} {i : E}
  {l : List (Line E)} {ρ : D → ℕ} {p : V → ℚ}
variable {T : Finset (Era V E)} {r q : Era V E} {Y : ℚ}
    {Z L K : Finset (TrialID V E)} {a : TrialID V E} {W J : Finset V}

variable [Fintype D]
open Stop


namespace Meter

def isX (U : Finset V) (r : Era V E) := heldAt r U = 1

def isEp (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (ρ : D → ℕ)
    (b : Finset V → Crown V) (U : Finset V) (r : Era V E) :=
  live U 2 r ∧ ¬ Leads g P F ρ U r ∧ hasU (b U) r ∧ ¬ bare g P F T U r

def isEa (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (ρ : D → ℕ)
    (b : Finset V → Crown V) (U : Finset V) (r : Era V E) :=
  bare g P F T U r ∧ ¬ Leads g P F ρ U r ∧ hasU (b U) r

def isH2 (b : Finset V → Crown V) (U : Finset V) (r : Era V E) :=
  heldAt r U = 2 ∧ ¬hasU (b U) r
def isH3 (b : Finset V → Crown V) (U : Finset V) (r : Era V E) :=
  3 ≤ heldAt r U ∧ ¬hasU (b U) r

def volume (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (u : Finset V → Era V E → Prop) := ∑ U ∈ g.parts (P ∪ F), height T (u U)
omit [Fintype D] in
theorem vnn (u : Finset V → Era V E → Prop) : 0 ≤ volume g P F T u :=
  sum_nonneg fun _ _ => height_nn .. 

def read (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (ρ : D → ℕ) (b : Finset V → Crown V) : Exposure where
  G := volume g P F T (Leads g P F ρ)
  X := volume g P F T isX
  Ep := volume g P F T (isEp g P F T ρ b)
  Ea := volume g P F T (isEa g P F T ρ b)
  H2 := volume g P F T (isH2 b)
  H3 := volume g P F T (isH3 b)
  nonneg := ⟨vnn _,vnn _,vnn _,vnn _,vnn _,vnn _⟩

end Meter

/-- The front representative, runner-up, and grantor all belong to the
actual material component. Clipping changes none of these identities. -/
structure Allocation (g : Net V E D) (P F : Finset E)
    (S : Finset V) (p : V → ℚ) (ρ : D → ℕ)
    (T : Finset (Era V E)) (b : Finset V → Crown V) : Prop where
  valid : ∀ U ∈ g.parts (P ∪ F), Hold S p (rank g ρ) U (b U)
  cutoff : ∀ U, (b U).s = clipped g P F T U
  tenure : ∀ U, (b U).lead = height T (Leads g P F ρ U)

namespace Scene
open Meter
variable (c : Scene g P F h S p ρ Y T K)
  {b : Finset V → Crown V} (u : Allocation g P F S p ρ T b)
include c

theorem allocation [Nonempty V] : ∃ b, Allocation g P F S p ρ T b := by
  let v := Classical.arbitrary V
  let _ : Nonempty (Crown V) := ⟨⟨v,v,v,0,0⟩⟩
  choose! a ha using (fun U hU => c.crown (U:=U) hU)
  exact ⟨fun U => changeTimes (a U) (clipped g P F T U) (height T (Leads g P F ρ U)),
    fun U hu => (ha U hu).replace _ _,fun _ => rfl,fun _ => rfl⟩

include u

theorem owner_legal (hu : U ∈ g.parts (P ∪ F)) :
    (b U).Valid S p (rank g ρ) U := by
  have hb := u.valid U hu
  refine ⟨?_,?_,?_,?_,hb.head,hb.active,?_⟩
  · rw [u.cutoff]
    exact height_nn ..
  · rw [u.cutoff,c.b_eq hb]
    exact incl fun _ _ h => h.1
  · rw [u.tenure]
    exact height_nn ..
  · rw [u.tenure,c.b_eq hb]
    exact incl fun _ hr he => (c.leading hr he hb).1
  · rw [u.cutoff]
    exact c.inactive_third hu hb

theorem gap_split (hu : U ∈ g.parts (P ∪ F)) :
    (b U).b p U - min ((b U).b p U) (p (b U).u) =
      height T (isH2 b U) + height T (isH3 b U) := by
  rw [c.gap (u.valid _ hu),layers,layers,layers,← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  simp only [live,isH2,isH3]
  by_cases h : hasU (b U) r
  · simp [h]
  · simp only [h,not_false_eq_true,and_true]
    split_ifs <;> first | omega | simp_all only [add_zero,zero_add]

theorem single_split (hu : U ∈ g.parts (P ∪ F)) :
    peak p U = height T (isX U) + (b U).b p U := by
  rw [c.high,c.b_eq (u.valid _ hu),layers,layers,layers,← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  rcases lt_trichotomy (heldAt r U) 1 with h|h|h
  · simp [isX,live,show heldAt r U=0 by omega]
  · simp [isX,live,h]
  · simp [isX,live,h.le,show 2 ≤ heldAt r U from h,h.ne']

theorem loose (hu : U ∈ g.parts (P ∪ F)) :
    max 0 ((b U).s - (b U).lead) ≤
      height T (isEa g P F T ρ b U) +
        (b U).b p U - min ((b U).b p U) (p (b U).u) := by
  rw [u.cutoff,u.tenure,clipped,← height_diff (c.bare_lower U) (c.lower_lead U),
    add_sub_assoc,c.gap (u.valid _ hu),layers,layers,layers,← sum_add_distrib]
  apply sum_le_sum
  intro r _
  have hh := r.pos
  by_cases h₁ : bare g P F T U r
  · have h₀ := h₁.1
    simp only [isEa,h₁,h₀,true_and]
    split_ifs <;> first | linarith | tauto
  · simp only [isEa,h₁,false_and,↓reduceIte]
    split <;> linarith

end Scene
end
end R65.Public
