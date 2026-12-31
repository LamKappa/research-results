import RP.SF165.Stop.Units
import RP.SF165.Stop.Mean
import RP.SF167.FiniteRows
import RP.SF167.Codec

/-! Integer decomposition of the length-one clock with three-person
protection. Each successful unit column has exactly width microcopies.
The distinguished all-singletons interval has length 3h²/2. -/

namespace R65.Stop.Units
noncomputable section
open Finset
open scoped Classical

variable {V W : Type} [DecidableEq V] {s b : Finset V} {l : List W} {w : W}
    {a : W → Finset V} {p : V → ℚ} {v : V} {d : V → ℕ} {c : ℚ}

def width : ℕ := 2*D-3
def seats : ℕ := (2*D^2-3)*copies
def visits : ℕ := width*copies
def bulk : ℚ := 3*Cfg.h^2/2
def weight : ℚ := 1/(2*(D:ℚ)^2*copies)
abbrev Cell := Fin seats

theorem seats_pos : 0 < seats := by decide
def first : Cell := ⟨0,seats_pos⟩
theorem counted : (univ : Finset Cell).card = seats := by rw [card_univ,Fintype.card_fin]
theorem small : visits ≤ seats := by decide
theorem spare_room : (visits:ℚ) ≤ Cfg.h*seats := by
  norm_num [seats,visits,width,copies,D,Cfg.h]
theorem total_weight : bulk + weight * (seats:ℚ) = 1 := by
  norm_num [seats,copies,D,bulk,weight,Cfg.h]
theorem visit_weight : bulk + weight * (visits:ℚ) = Cfg.h := by
  norm_num [visits,copies,width,D,bulk,weight,Cfg.h]
theorem bulk_pos : 0 < bulk := by norm_num [bulk,Cfg.h]
theorem weight_pos : 0 < weight := by norm_num [copies,D,weight]
theorem weight_le : weight * (visits:ℚ) ≤ Cfg.h :=
  le_trans (le_add_of_nonneg_left bulk_pos.le) visit_weight.le

abbrev Row (W : Type) := Cell → List W

def covered (a : W → Finset V) (l : List W) : Finset V := (l.map a).toFinset.biUnion id

theorem in_covered : v ∈ covered a l ↔ ∃ w ∈ l, v ∈ a w := by
  simp [covered]

@[simp] theorem covered_empty (a : W → Finset V) : covered a [] = ∅ := by simp [covered]

theorem covered_add (a : W → Finset V) (w : W) (l : List W) :
    covered a (w::l) = a w ∪ covered a l := by simp [covered]

def place (b : Row W) (j : Cell) (w : W) : Row W :=
  fun i => if i=j then w :: b i else b i

def overlap (a : W → Finset V) (p : V → ℚ) (b : Row W) (w : W) (j : Cell) :=
  mass p (a w ∩ covered a (b j))

def slot (a : W → Finset V) (p : V → ℚ) (b : Row W) (w : W) :=
  R67.ForestDP.argmin (overlap a p b w) univ.serial first

def issue (a : W → Finset V) (p : V → ℚ) (w : W) (b : Row W) :=
  place b (slot a p b w) w

def assign (a : W → Finset V) (p : V → ℚ) (l : List W) : Row W :=
  l.foldr (issue a p) (fun _ => [])

omit [DecidableEq V] in
theorem place_sum (b : Row W) (j : Cell) (w : W) (f : List W → ℚ) :
    ∑ i, f (place b j w i) = (∑ i, f (b i)) + (f (w::b j) - f (b j)) := by
  have h (i : Cell) :
      f (place b j w i) = f (b i) + if i=j then f (w::b j)-f (b j) else 0 := by
    by_cases he : i=j
    · subst i
      rw [place,ite_eq_left rfl,ite_eq_left rfl]
      ring
    simp [place,he]
  rw [sum_congr rfl (fun i _ => h i),sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]

omit [DecidableEq V] in
theorem place_count (b : Row W) (j : Cell) (w : W) (f : List W → ℕ)
    (n : ℕ) (h : f (w::b j)=f (b j)+n) :
    ∑ i, f (place b j w i) = (∑ i, f (b i)) + n := by
  have hh (i : Cell) : f (place b j w i) = f (b i) + if i=j then n else 0 := by
    by_cases he : i=j
    · subst i; simp [place,h]
    simp [place,he]
  rw [sum_congr rfl (fun i _ => hh i),sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]

end
end R65.Stop.Units
