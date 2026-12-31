import BOne.PaidUse
import Word3.IndexBuild
import Word3.Subcall

/-! A local invocation of the signed dictionary builder. At
offset 17 the key/weight pairs begin. The trie follows them.
All control cells are private to the invocation. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 8500
namespace BOne.Dict
open Word3 Word3.Ram Word3.Trie BOne.Arrays
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {B N d S T : X → ℕ} {k : (x : X) → Fin (N x) → ℕ}
    {v : (x : X) → Fin (N x) → ℤ}

def head (n : ℕ) := 17+2*n
def size (n d : ℕ) := Trie.Batch.span (head n) n d
def room (N d : X → ℕ) (x : X) := size (N x) (d x)
def pad {α : Type} [Zero α] {n : ℕ} (k : Fin n → α) (i : ℕ) :=
  if h : i < n then k ⟨i,h⟩ else 0

def ctrl (n d i : ℕ) : ℤ :=
  if i = 0 then (head n:ℤ) else if i = 6 then (n:ℤ) else
    if i = 7 then 17 else if i = 16 then (d:ℤ) else 0

def word {n : ℕ} (d : ℕ) (k : Fin n → ℕ) (v : Fin n → ℤ) (i : ℕ) : ℤ :=
  if i < 17 then ctrl n d i else
    let j := i-17
    if j%2=0 then ((pad k (j/2):ℕ):ℤ) else pad v (j/2)

def tape (d : X → ℕ) {N : X → ℕ} (k : (x : X) → Fin (N x) → ℕ)
    (v : (x : X) → Fin (N x) → ℤ) (x : X) (i : Fin (head (N x))) :=
  word (d x) (k x) (v x) i.val

def total {n : ℕ} (k : Fin n → ℕ) (v : Fin n → ℤ) (t : ℕ) :=
  ∑ i, if k i = t then v i else 0

theorem sum_eq {n : ℕ} (k : Fin n → ℕ) (v : Fin n → ℤ) :
    Trie.Batch.amount n (pad k) (pad v) 0 = total k v := by
  funext t
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [pad,i.isLt]

theorem size_ge (n d : ℕ) : head n ≤ size n d := by
  unfold size Trie.Batch.span past edge
  omega

theorem exposed {n d a : ℕ} {k : Fin n → ℕ} {v : Fin n → ℤ} {m : Store}
    (h : Fill.Installed (n:=head n) m a (fun i => word d k v i.val)) :
    let z := Relocate.view a m
    z 0 = (head n:ℤ) ∧ z 6 = (n:ℤ) ∧ z 7 = 17 ∧ z 16 = (d:ℤ) ∧
      Trie.Batch.Installed z 17 n (pad k) (pad v) := by
  intro z
  refine ⟨h ⟨0,by unfold head;omega⟩,h ⟨6,by unfold head;omega⟩,
    h ⟨7,by unfold head;omega⟩,h ⟨16,by unfold head;omega⟩,?_⟩
  intro i hi
  have e := h ⟨17+2*i,by unfold head;omega⟩
  have f := h ⟨17+2*i+1,by unfold head;omega⟩
  dsimp only [word] at e f
  rw [ite_eq_right (by omega),ite_eq_left (by omega),show (17+2*i-17)/2 = i by omega] at e
  rw [ite_eq_right (by omega),ite_eq_right (by omega),show (17+2*i+1-17)/2 = i by omega] at f
  exact ⟨e,f⟩

end BOne.Dict
