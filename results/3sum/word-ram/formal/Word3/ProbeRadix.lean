import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Stable binary grouping with stored group lengths. Empty children stop
immediately. Build work counts a visit at every node, two digit tests
per item at internal nodes, and a traversal at each occupied leaf to
record its length. A count-only search reads the stored length.
-/
set_option autoImplicit false
namespace Word3.Probe.Radix

structure Bucket (α : Type) where
  items : List α
  count : ℕ

inductive Tree (α : Type) where
  | leaf (x : Bucket α)
  | split (even odd : Tree α)

structure Build (α : Type) where
  tree : Tree α
  visits : ℕ

variable {α : Type}

def empty : Bucket α := ⟨[],0⟩

def build : ℕ → (α → ℕ) → List α → Build α
  | 0, _, xs => ⟨.leaf ⟨xs,xs.length⟩,1+xs.length⟩
  | _+1, _, [] => ⟨.leaf empty,1⟩
  | n+1, f, x::xs =>
    let ys := x::xs
    let l := build n (fun a => f a / 2) (ys.filter (fun a => f a % 2 == 0))
    let r := build n (fun a => f a / 2) (ys.filter (fun a => f a % 2 != 0))
    ⟨.split l.tree r.tree,1 + 2*ys.length + l.visits + r.visits⟩

def fetch : Tree α → ℕ → Bucket α
  | .leaf b, q => if q = 0 then b else empty
  | .split l r, q => if q % 2 = 0 then fetch l (q/2) else fetch r (q/2)

def path : Tree α → ℕ → ℕ
  | .leaf _, _ => 1
  | .split l r, q => 1 + if q % 2 = 0 then path l (q/2) else path r (q/2)

def stored : Tree α → ℕ
  | .leaf b => 1 + b.items.length
  | .split l r => 1 + stored l + stored r

private theorem sizes (xs : List α) (f : α → ℕ) :
    (xs.filter (fun a => f a % 2 == 0)).length +
      (xs.filter (fun a => f a % 2 != 0)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.filter_cons,beq_iff_eq,bne_iff_ne]
    split_ifs <;> simp only [List.length_cons] <;> omega

theorem build_counts (n : ℕ) (f : α → ℕ) (xs : List α) :
    stored (build n f xs).tree ≤ (build n f xs).visits ∧
    (build n f xs).visits ≤ (4*n+1)*xs.length + 1 ∧
    ∀ q, path (build n f xs).tree q ≤ n+1 := by
  induction n generalizing f xs with
  | zero =>
    simp only [build,stored,path]
    exact ⟨le_rfl,by omega,fun _ => le_rfl⟩
  | succ n ih =>
    cases xs with
    | nil => simp [build,stored,path,empty]
    | cons x xs =>
      obtain ⟨hs,hl,hp⟩ := ih (fun a => f a/2) ((x::xs).filter (fun a => f a % 2 == 0))
      obtain ⟨ht,hr,hq⟩ := ih (fun a => f a/2) ((x::xs).filter (fun a => f a % 2 != 0))
      have hh := sizes (x::xs) f
      simp only [build,stored,path]
      refine ⟨by omega,?_,?_⟩
      · have hv := congrArg ((4*n+1)*·) hh
        have hz : 0 < (x::xs).length := by simp
        linarith only [hl,hr,hv,hz]
      · intro q
        split <;> first | exact (by rw [add_comm]; exact Nat.succ_le_succ (hp _))
                        | exact (by rw [add_comm]; exact Nat.succ_le_succ (hq _))

def bucket (f : α → ℕ) (xs : List α) (q : ℕ) := xs.filter fun a => f a == q

private theorem more (f : α → ℕ) (xs : List α) {q : ℕ} {b : α → Bool}
    (hb : ∀ x, b x = true ↔ f x % 2 = q % 2) :
    bucket (fun x => f x / 2) (xs.filter b) (q/2) = bucket f xs q := by
  unfold bucket
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,beq_iff_eq,hb]
  omega

theorem fetch_ok (n : ℕ) (f : α → ℕ) (xs : List α) (q : ℕ)
    (hf : ∀ x ∈ xs, f x < 2^n) :
    fetch (build n f xs).tree q = ⟨bucket f xs q,(bucket f xs q).length⟩ := by
  induction n generalizing f xs q with
  | zero =>
    have he : bucket f xs q = if q=0 then xs else [] := by
      by_cases h : q=0
      · rw [ite_eq_left h,bucket,List.filter_eq_self.mpr]
        intro a ha
        have hx := hf a ha
        simp at hx
        simp [h,hx]
      · rw [ite_eq_right h,bucket,List.filter_eq_nil_iff.mpr]
        intro a ha
        have hx := hf a ha
        simp at hx
        simp [hx,Ne.symm h]
    rw [build,fetch,he]
    split <;> rfl
  | succ n ih =>
    cases xs with
    | nil => simp [build,fetch,bucket,empty]
    | cons x xs =>
      have hl (b : α → Bool) (y : α) (hy : y ∈ (x::xs).filter b) : f y / 2 < 2^n := by
        have hh := hf y (List.mem_filter.mp hy).1
        rw [pow_succ] at hh
        omega
      rw [build,fetch]
      split
      · rename_i hq
        rw [ih _ _ _ (hl _),more f (x::xs) (by intro y; simp [hq])]
      · rename_i hq
        rw [ih _ _ _ (hl _),more f (x::xs) (by intro y; simp; omega)]

end Word3.Probe.Radix
