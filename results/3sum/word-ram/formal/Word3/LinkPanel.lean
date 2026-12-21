import Word3.LinkDisplacements
import Word3.ProbeBudget

/-! A panel holds all lane data and the same displacement matrix for
every pass. Its row order is independent of the displacement. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Orbit Orbit.Shifts Finset Ram
open scoped Classical

variable {X : Type} {C : Context X} {p k : ℕ} {n d a : X → ℕ}
open Phys Axes

variable {α : Type} [Fact p.Prime] {b : Fixed p k}

structure Panel (α : Type) {p k : ℕ} (b : Fixed p k) where
  d : ℕ
  a : ℕ
  v : ℕ
  L : AxisLane α p d k a v
  R : Shifts.Rows (Fin a) (ell p d) k
  ξ : ℕ → α
  η : ℕ → α
  ζ : ℕ → α
  orderA : Indexes L.left ξ
  orderB : Indexes L.right η
  orderC : Indexes L.target ζ

namespace Panel
variable (P : Panel α b)

abbrev len := ell p P.d
abbrev tag := Pass b (Fin P.a) P.d
abbrev Cell := Point α p P.d (Fin P.a) (HeaderSpace p k) (SourceEnd p k)
abbrev phases := Fintype.card P.tag

def piece (g : Name p P.d) (s : P.tag) : Sample α b :=
  ⟨P.d,P.a,P.v,P.L,s.2.1,P.R,g,s.2.2,s.1,P.ξ,P.η,P.ζ,P.orderA,P.orderB,P.orderC⟩

def atOrdinal (hb : 0 < b.batches) {j : ℕ} (hj : j ≤ P.len) (i : ℕ) : Sample α b :=
  let u := ordinal (b:=b) hb P.d P.a hj i
  P.piece u.1 u.2

def extent (j : ℕ) := (2^j-1)*P.phases

def rightCodec := rightCode p P.d k P.a
def leftCodec := leftCode p P.d k P.a P.v

def amount {j : ℕ} (hj : j ≤ P.len) :=
  W b P.R P.L P.rightCodec P.leftCodec hj

def duration {j : ℕ} (hj : j ≤ P.len) (full : Bool) :=
  totalWork b P.R P.L P.rightCodec P.leftCodec hj full

def value :=
  ∑ j : Fin (P.len+1), P.amount (Nat.le_of_lt_succ j.isLt)*2^(P.len-j.val)

def tally :=
  ∑ j : Fin (P.len+1), P.duration (Nat.le_of_lt_succ j.isLt) false

variable (hb : 0 < b.batches) {j : ℕ} (hj : j ≤ P.len)

omit [Fact p.Prime] in
theorem extent_eq :
    P.extent j = (Probe.moves hj ×ˢ (univ : Finset P.tag)).card := by
  rw [card_product,card_univ,extent]
  have he : 2^j-1 = (Probe.moves hj).card := by have := moves_count hj;omega
  rw [he]

omit [Fact p.Prime] in
theorem sum_eq {M : Type} [AddCommMonoid M] (f : Sample α b → M) :
    ((List.range (P.extent j)).map (fun i => f (P.atOrdinal hb hj i))).sum =
      ∑ g ∈ Probe.moves hj, ∑ t : P.tag, f (P.piece g t) := by
  have p0 := all_index (b:=b) (a:=P.a) hb hj
  have q := (p0.map (fun u => f (P.piece u.1 u.2))).sum_eq
  rw [List.map_map,←List.sum_toFinset _ (nodup_toList _),toList_toFinset,
    sum_product,←P.extent_eq hj] at q
  exact q

theorem amount_eq :
    ((List.range (P.extent j)).map (fun i => (P.atOrdinal hb hj i).count)).sum =
    P.amount hj := by
  rw [P.sum_eq hb hj Sample.count,amount,W]
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro s _
  exact (readPass_exact b P.R g P.L P.rightCodec P.leftCodec s).symm

theorem duration_eq (full : Bool) :
    ((List.range (P.extent j)).map (fun i => (P.atOrdinal hb hj i).work full)).sum =
    P.duration hj full :=
  P.sum_eq hb hj (fun s => s.work full)

theorem duration_min (full : Bool) :
    P.extent j ≤ P.duration hj full := by
  rw [extent_eq _ hj,card_product,card_univ,duration,totalWork]
  have h (g : Name p P.d) : Fintype.card P.tag ≤
      ∑ s : P.tag, passWork b P.R g P.L P.rightCodec P.leftCodec full s := by
    have he := sum_le_sum (s:=(univ : Finset P.tag)) (fun s _ => work_pos (P.piece g s) full)
    simp only [sum_const,card_univ,smul_eq_mul,mul_one] at he
    exact he
  have hh := sum_le_sum (s:=Probe.moves hj) (fun g _ => h g)
  simpa only [sum_const,smul_eq_mul] using hh

end Panel
end Word3.Probe.Link
