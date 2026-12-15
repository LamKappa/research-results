import Evidence.Packing
import Evidence.Recover

namespace Evidence.Band
open RealT4 RealT4.AP RealT4.Machine
noncomputable section

/-- A tabulation writes each result once at its ordinary index. -/
def table {α : Type} (n : ℕ) (f : ℕ → α) := ((List.range n).map f).toArray
def atD {α : Type} (v : Array α) (i : ℕ) (z : α) := v[i]?.getD z

theorem table_get {α} {n i : ℕ} (hi : i < n) (f : ℕ → α) (z : α) :
    atD (table n f) i z = f i := by
  simp [atD,table,List.getElem?_map,List.getElem?_range hi]

theorem table_size {α} (n : ℕ) (f : ℕ → α) : (table n f).size = n := by simp [table]

def emit {α : Type} (h : ℕ) (l : List α) (key : α → ℕ) (value : α → ℤ) :=
  l.foldl (fun t x =>
    Tree.write h (key x) (Tree.fetch h (key x) t (0:ℤ)+value x) t) .empty

theorem read_emit {α : Type} {h : ℕ} (l : List α) (k : α → ℕ) (v : α → ℤ)
    (hk : ∀ x ∈ l, k x < 2^h) {i : ℕ} (hi : i < 2^h) :
    Tree.fetch h i (emit h l k v) 0 = total l (fun x => if k x=i then v x else 0) := by
  let body := fun (t : Machine.Tree ℤ) (x : α) => Tree.write h (k x) (Tree.fetch h (k x) t 0+v x) t
  suffices aux : ∀ t, Tree.fetch h i (l.foldl body t) 0 =
      Tree.fetch h i t 0 + total l (fun x => if k x=i then v x else 0) by
    rw [emit,aux .empty,Tree.fetch_empty,zero_add]
  intro t
  induction l generalizing t with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun y hy => hk y (by simp [hy])),total_cons]
    unfold body
    rw [Tree.fetch_write hi (hk x (by simp))]
    by_cases he : i=k x <;> simp [he,Ne.symm,add_assoc]

/-- Streaming generation of a ladder. All long shifts are additions. -/
def powers (k : ℕ) : ℕ → ℤ × Array ℤ
  | 0 => (1,#[])
  | l+1 =>
    let r := powers k l
    (Register.twice k r.1,r.2.push r.1)

theorem powers_ok (k l : ℕ) :
    (powers k l).1 = 2^(k*l) ∧ (powers k l).2.size = l ∧
    ∀ i < l, (powers k l).2[i]? = some (2^(k*i)) := by
  induction l with
  | zero => simp [powers]
  | succ l ih =>
    obtain ⟨hz,he,hr⟩ := ih
    simp only [powers,Register.twice_eq,hz,Array.size_push,he]
    refine ⟨by rw [Nat.mul_succ,pow_add,mul_comm],True.intro,?_⟩
    intro i hi
    rw [Array.getElem?_push,he]
    by_cases h : i<l
    · simp [ne_of_lt h,hr i h]
    · have eq : i=l := by omega
      subst i; simp

/-- Ordinary s by D table of wide registers. An input to a call is a
strided read of the ladder. All s outputs of a call are shared. -/
def firstPass (F : Wide) (s D k : ℕ) :=
  let a := (powers k (s*D)).2
  table D (fun v => table s (F (fun j => atD a (j*D+v) 0)))

def firstEntry (A : Array (Array ℤ)) (i v : ℕ) := atD (atD A v #[]) i 0

theorem first_ok {s D i v : ℕ} {F : Wide} {M : Matrix} (hl : Linear s M F)
    (hi : i<s) (hv : v<D) (k : ℕ) :
    firstEntry (firstPass F s D k) i v = weights s D k M i v := by
  unfold firstEntry firstPass
  rw [table_get hv,table_get hi,hl _ _ hi]
  apply Finset.sum_congr rfl
  intro j hj
  have h := Nat.mul_le_mul_right D (Finset.mem_range.mp hj)
  rw [Nat.succ_mul] at h
  rw [atD,(powers_ok k (s*D)).2.2 _ (by omega)]
  rfl

def three (h D : ℕ) (r : ℕ → ℕ) (A : Array (Array ℤ))
    (X : List Left) (Y : List Right) (Z : List Query) :=
  let w := emit h Z (fun z => z.2.1) (fun z => firstEntry A (r z.1) (slotOf D z))
  let v := emit h Y Prod.fst (fun y => Tree.fetch h y.2.1 w 0)
  emit h X (fun x => r x.1) (fun x => Tree.fetch h x.2.1 v 0)

end
end Evidence.Band
