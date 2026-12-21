import Word3.ProbeCuts
import Word3.ProbeDirectory

/-! Two sparse dictionaries for a fixed interval and a fixed displacement.
Keys include full labels; leaves retain record indices and all free strings.
No validity test is performed on the extensions before charging them. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Word3.Probe
open Orbit Finset
open scoped Classical

structure Lanes (α S F D Y : Type) where
  left : Finset α
  right : Finset α
  target : Finset α
  x : α → Entry S F D Y
  y : α → Entry S F D Y
  z : α → Entry S F D Y

structure Adapter (F D U K : Type) where
  ask : F × D → K
  offer : F → K
  fixed : F × D → F → F × D
  extra : U → F × D

variable {α F D U K Y : Type} {p d : ℕ} [Fact p.Prime]
  [AddCommGroup F] [AddCommGroup D] [AddCommGroup Y]
  (L : Lanes α (Direct p d) F D Y) (A : Adapter F D U K)
  (τ : Origin d) (g : Name p d)

abbrev Request (α : Type) {n : ℕ} (g : Binary n) := α × Static g
abbrev Query (α : Type) {n : ℕ} (g : Binary n) := Request α g × α
abbrev Ticket (α U : Type) {n : ℕ} (g : Binary n) := α × Toggle g × U
abbrev Returned (α U : Type) {n : ℕ} (g : Binary n) := Query α g × Ticket α U g

def lock (u : Entry (Direct p d) F D Y) : F × D := (u.1.2,u.2.1)
def high (u : Entry (Direct p d) F D Y) : Direct p d × F × D := (u.1.1, lock u)
def askKey (x : Request α g) :=
  (wanted τ g (L.z x.1).1.1 x.2, A.ask (lock (L.z x.1)))
def offerKey (b : α) := ((L.y b).1.1, A.offer (L.y b).1.2)

def known (q : Query α g) : Entry (Direct p d) F D Y :=
  let c := L.z q.1.1
  let b := L.y q.2
  let v := A.fixed (lock c) b.1.2
  ((firstDirect τ c.1.1 (fixedBits g q.1.2),v.1),(v.2-b.2.1,c.2.2-b.2.2))

def translation (u : Toggle g × U) : Entry (Direct p d) F D Y :=
  ((-digitRaw p (freeBits g u.1),(A.extra u.2).1),((A.extra u.2).2,0))

def storedKey (a : Ticket α U g) :=
  L.x a.1 - translation (p:=p) (d:=d) A g a.2 (Y:=Y)

def name (h : Returned α U g) := combine g h.1.1.2 h.2.2.1

def requests := L.target ×ˢ (univ : Finset (Static g))

variable [Fintype U]

def tickets := L.left ×ˢ (univ : Finset (Toggle g × U))

variable [DecidableEq K] [DecidableEq F] [DecidableEq D] [DecidableEq Y]

def hits := (requests L g ×ˢ L.right).filter fun q =>
  offerKey L A q.2 = askKey L A τ g q.1

def returns := (hits L A τ g ×ˢ tickets (U:=U) L g).filter fun h =>
  storedKey L A g h.2 = known L A τ g h.1

omit [AddCommGroup F] [AddCommGroup D] [AddCommGroup Y]
    [Fintype U] [DecidableEq F] [DecidableEq D] [DecidableEq Y] in
theorem hit_iff (q : Query α g) : q ∈ hits L A τ g ↔
    q.1.1 ∈ L.target ∧ q.2 ∈ L.right ∧
    (L.y q.2).1.1 = wanted τ g (L.z q.1.1).1.1 q.1.2 ∧
    A.offer (L.y q.2).1.2 = A.ask (lock (L.z q.1.1)) := by
  simp only [hits,requests,mem_filter,mem_product,mem_univ,and_true,offerKey,askKey,Prod.mk.injEq,and_assoc]

theorem return_iff (h : Returned α U g) : h ∈ returns L A τ g ↔
    h.1 ∈ hits L A τ g ∧ h.2.1 ∈ L.left ∧
      L.x h.2.1 = known L A τ g h.1 + translation A g h.2.2 := by
  simp only [returns,tickets,mem_filter,mem_product,mem_univ,and_true,storedKey,sub_eq_iff_eq_add,and_assoc]

theorem exact_tags (h : Returned α U g) (hh : h ∈ returns L A τ g) :
    (L.x h.2.1).1.1 = firstDirect τ (L.z h.1.1.1).1.1 (name g h) ∧
    (L.x h.2.1).1.2 = (A.fixed (lock (L.z h.1.1.1)) (L.y h.1.2).1.2).1 +
      (A.extra h.2.2.2).1 ∧
    (L.x h.2.1).2.1 + (L.y h.1.2).2.1 =
      (A.fixed (lock (L.z h.1.1.1)) (L.y h.1.2).1.2).2 + (A.extra h.2.2.2).2 ∧
    (L.x h.2.1).2.2 + (L.y h.1.2).2.2 = (L.z h.1.1.1).2.2 := by
  rw [(return_iff L A τ g h).mp hh |>.2.2]
  simp only [known,translation,name,firstDirect,dig,digit_split,Prod.fst_add,Prod.snd_add,
    add_zero,sub_add_cancel,true_and]
  constructor
  · abel
  · simp only [and_true]
    abel

theorem nonzero (hp : 4 < p) (hg : g ≠ 0) (h : Returned α U g) (hh : h ∈ returns L A τ g) :
    (L.x h.2.1).1.1 + (L.y h.1.2).1.1 ≠ (L.z h.1.1.1).1.1 := by
  have he := (hit_iff L A τ g h.1).mp ((return_iff L A τ g h).mp hh).1
  have hx := mismatch hp τ hg (L.z h.1.1.1).1.1 (name g h)
  rw [(exact_tags L A τ g h hh).1,he.2.2.1]
  simpa only [name,combine_still] using hx

end Word3.Probe
