import Word3.KronAlgebra
import Word3.ZeroCell
import Word3.Numbering

/-!
A physical column is indexed by channel, moment degree, and ordered
monomial. Within the column we keep the original target position and the
complete high label. Equal target values never identify two addresses.
-/

namespace Word3.Columns

open Word3.Ram Word3.Zero Word3.Cell
open Word3.Zero.Low.Emit Word3.Zero.Low.Packet

inductive Channel where
  | unit | count | signed
  deriving DecidableEq

def weight {n : ℕ} (a f : Fin n → ℤ) : Channel → ℤ → ℤ
  | .unit => fun _ => 1
  | .count => channel a
  | .signed => Grouped.mass a f

structure Job (D : ℕ) where
  kind : Channel
  order : ℕ
  index : Word3.Zero.Term D order

def atDegree (D : ℕ) (kind : Channel) (j : ℕ) : List (Job D) :=
  (terms D j).map fun t => ⟨kind,j,t⟩

def segment (D : ℕ) (kind : Channel) (J : ℕ) : List (Job D) :=
  (List.range (J+1)).flatMap (atDegree D kind)

def schedule (D K : ℕ) :=
  segment D .unit (2*K) ++ (segment D .count K ++ segment D .signed K)

def rows (u : Tables) : Rows := u.unit ++ (u.count ++ u.signed)
def entriesOf (u : Tables) := (rows u).flatten

def idAt (H : ℕ) (j i : ℕ) := j*H+i

def cellID {p h n : ℕ} [NeZero p] (j : Fin n) (E : Rank.Dig p h) : ℕ :=
  idAt (p^h) j.val (Numbering.labels p h E).val

def cellCount (p h n : ℕ) := n*p^h

variable {p h n D d K : ℕ}

theorem cellID_lt [NeZero p] (j : Fin n) (E : Rank.Dig p h) :
    cellID j E < cellCount p h n := Kron.block_lt j.isLt (Numbering.labels p h E).isLt

theorem cellID_inj [NeZero p] {j k : Fin n} {E F : Rank.Dig p h}
    (he : cellID j E = cellID k F) : j = k ∧ E = F := by
  obtain ⟨h₁,h₂⟩ := Kron.block_inj (Numbering.labels p h E).isLt (Numbering.labels p h F).isLt he
  exact ⟨Fin.ext h₁,(Numbering.labels p h).injective (Fin.ext h₂)⟩

theorem cellID_surj [NeZero p] {z : ℕ} (hz : z < cellCount p h n) :
    ∃ j : Fin n, ∃ E : Rank.Dig p h, cellID j E = z := by
  obtain ⟨j,i,hi,hz'⟩ := Kron.split_index (Nat.pow_pos (NeZero.pos p)) hz
  exact ⟨j,(Numbering.labels p h).symm ⟨i,hi⟩,by
    rw [cellID,Equiv.apply_symm_apply]
    exact hz'.symm⟩

theorem cellID_div [NeZero p] (j : Fin n) (E : Rank.Dig p h) :
    cellID j E / p^h = j.val := by
  rw [cellID,idAt,Nat.mul_comm j.val,Nat.mul_add_div (Nat.pow_pos (NeZero.pos _)),
    Nat.div_eq_of_lt (Numbering.labels p h E).isLt,Nat.add_zero]

theorem segment_length (D J : ℕ) (c : Channel) :
    (segment D c J).length = queries D J := by
  simp only [segment, List.length_flatMap,atDegree,List.length_map,terms_length,queries]

theorem schedule_length (D K : ℕ) :
    (schedule D K).length = requestCount D K := by
  rw [schedule, List.length_append, List.length_append, segment_length,
    segment_length,segment_length,requestCount,Nat.add_assoc]

theorem flatten_spec (D J : ℕ) (kind : Channel) (f : Job D → ℤ) :
    (rowsSpec J (fun j t => f ⟨kind,j,t⟩)).flatten = (segment D kind J).map f := by
  rw [rowsSpec,segment,List.map_flatMap,List.flatMap_def]
  congr 2
  funext j
  simp only [rowSpec,atDegree,List.map_map,Function.comp_def]

def tabulate (K : ℕ) (f : Job D → ℤ) : Tables where
  unit := rowsSpec (2*K) fun j t => f ⟨.unit,j,t⟩
  count := rowsSpec K fun j t => f ⟨.count,j,t⟩
  signed := rowsSpec K fun j t => f ⟨.signed,j,t⟩

theorem tabulate_flat (f : Job D → ℤ) (K : ℕ) :
    entriesOf (tabulate K f) = (schedule D K).map f := by
  simp only [entriesOf,rows,tabulate,List.flatten_append,flatten_spec,schedule,List.map_append]

def Shape (D K : ℕ) (u : Tables) : Prop :=
  aligned D (2*K) (degrees K) (rows u) ∧ (tape (rows u)).length = words D K ∧
    (entriesOf u).length = requestCount D K

theorem tabulate_shape (f : Job D → ℤ) (K : ℕ) : Shape D K (tabulate K f) := by
  obtain ⟨h₁,h₂,_⟩ := raw_spec (x := fun _ => 0) K
    (fun j t => f ⟨.unit,j,t⟩) (fun j t => f ⟨.count,j,t⟩) (fun j t => f ⟨.signed,j,t⟩)
  exact ⟨h₁,h₂,by rw [tabulate_flat,List.length_map,schedule_length]⟩

/-- Source functions used by a single corrected column. -/
def left (x : Instance) (radix off : ℕ) (job : Job (d+1)) (z : ℤ) :=
  weight x.A x.f job.kind z * factor xTerm (src d radix off z) job.index

def right (x : Instance) (radix off : ℕ) (job : Job (d+1)) (z : ℤ) :=
  weight x.B x.g job.kind z * factor yTerm (src d radix off z) job.index

def localValue (x : Instance) (radix off : ℕ) (r : Finset Accounting.Pair)
    (job : Job (d+1)) :=
  bilinear r (left x radix off job) (right x radix off job)

theorem required_eq (x : Instance) (radix off d K : ℕ) (r : Finset Accounting.Pair) :
    Cell.required x d radix off K r = tabulate K (localValue (d := d) x radix off r) := rfl

theorem required_shape (x : Instance) (radix off d K : ℕ) (r : Finset Accounting.Pair) :
    Shape (d+1) K (Cell.required x d radix off K r) :=
  tabulate_shape (localValue (d := d) x radix off r) K

end Word3.Columns
