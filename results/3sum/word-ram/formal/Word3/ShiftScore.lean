import Word3.ShiftCost

/-! Sum over every direct name. This is the one non-polylogarithmic
loop in one conditional-moment evaluation, including the zero name. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Schedule
open Ram Orbit Orbit.Shifts
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X} {k : ℕ}
    {M N baseAt : X → ℕ} {R : (x : X) → Rows (Fin (M x)) (N x) k}
variable {s : X → ℕ} {g : (x : X) → Binary (N x)}
  {G : Type} [Fintype G] (D : Design G k)
open scoped Classical

theorem estimate_eq (b : Bool) {n a : ℕ} (s : ℕ) (R : Rows (Fin a) n k) :
    estimateNat D b (cells a n s) R =
      ∑ i : Fin (2^n), unitCost D b s R ((Numbering.labels 2 n).symm i) := by
  rw [(Numbering.labels 2 n).symm.sum_comp (unitCost D b s R)]
  have h : (Finset.univ : Finset (Binary n)).erase 0 =
      Finset.univ.filter (fun g => g ≠ 0) := by ext g;simp
  rw [estimateNat,h,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g _
  by_cases e : g=0 <;> simp [unitCost,e]

theorem estimate_read (b : Bool) (hm : Width C M) (hn : Width C N)
    (hs : NatFast C s) (h : Access C R) :
    NatLinear C (fun x => 2^N x)
      (fun x => estimateNat D b (cells (M x) (N x) (s x)) (R x)) := by
  let item := fun x i => unitCost D b (s x) (R x) ((Numbering.labels 2 (N x)).symm i)
  apply NatLinear.change (u:=fun x => ∑ i, item x i)
  · apply NatLinear.sum (f:=item) (hn.capacity 2)
    intro Y E π em z hz
    have hg : Series E (N:=N ∘ π) (fun y => (Numbering.labels 2 (N (π y))).symm (z y)) := by
      apply Series.of_label (hn.pull em)
      simpa using hz
    exact unit_fast D b (hm.pull em) (hn.pull em) (em.nat hs) (h.pull em) hg
  · exact fun _ => (estimate_eq D b _ _).symm

theorem score_read (hm : Width C M) (hn : Width C N)
    (hs : NatFast C s) (h : Access C R) :
    NatLinear C (fun x => 2^N x)
      (fun x => scoreNat D (cells (M x) (N x) (s x)) (R x)) := by
  simp only [scoreNat,Fintype.card_fin]
  exact ((estimate_read D false hm hn hs h).mul ((hm.capacity (prior D true)).linear _)).add
    ((estimate_read D true hm hn hs h).mul ((hm.capacity (prior D false)).linear _))

end Word3.Schedule
