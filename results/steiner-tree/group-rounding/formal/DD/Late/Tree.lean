import DD.Late.Fork
import DD.Reduce.Cap
namespace DD.Late
open KSum Finset Twig
noncomputable section
variable {V : Type}

def inner : BTree V → Bool
  | .tip _ => false
  | .fork .. => true

def cherry : BTree V → Bool
  | .fork _ (.tip _) _ (.tip _) _ => true
  | _ => false

def near (t : BTree V) (w : ℝ) := w+t.near
def potential (i j : BTree V) (H y w L : ℝ) :=
  if !inner i && inner j then min H (max 0 (y-w-L)) else 0

def cap : BTree V → ℝ → ℝ → ℝ
  | .tip _,_,_ => 0
  | .fork _ i a j b,w,L =>
    let H := min (near i a) (near j b)
    potential i j H (near j b) w L + potential j i H (near i a) w L

theorem pot_nn (i j : BTree V) {H : ℝ} (n : 0 ≤ H) (y w L : ℝ) :
    0 ≤ potential i j H y w L := by
  rw [potential];split;exact le_min n (le_max_left ..);exact le_rfl

theorem pot_le (i j : BTree V) {H : ℝ} (n : 0 ≤ H) (y w L : ℝ) :
    potential i j H y w L ≤ H := by rw [potential];split;exact min_le_left ..;exact n

theorem pot_go (i j : BTree V) (H y w L : ℝ) (n : 0 < potential i j H y w L) :
    potential i j H y w L ≤ y-w-L := by
  rw [potential] at n ⊢
  split at n <;> rename_i h
  · rw [ite_eq_left h]
    have hi := n.trans_le (min_le_right ..)
    have q : 0 < y-w-L := (lt_max_iff.mp hi).resolve_left (lt_irrefl _)
    rw [max_eq_right q.le];exact min_le_right ..
  · exact (lt_irrefl _ n).elim

theorem leg_nn {i : BTree V} {a : ℝ} (hi : i.Nonneg) (ha : 0 ≤ a) :
    0 ≤ near i a := add_nonneg ha (i.near_nonneg hi)

theorem cap_nn {i : BTree V} (hi : i.Nonneg) (w L : ℝ) : 0 ≤ cap i w L := by
  cases i with
  | tip => exact le_rfl
  | fork v i a j b =>
    have x := leg_nn hi.1 hi.2.1
    have y := leg_nn hi.2.2.1 hi.2.2.2
    exact add_nonneg (pot_nn _ _ (le_min x y) ..) (pot_nn _ _ (le_min x y) ..)

variable [DecidableEq V]
abbrev wet (U : Finset V) (t : BTree V) := ¬labels t ⊆ U

def pair (R : ℝ) (U : Finset V) (i : BTree V) (w : ℝ) := (table R U i).edge w

def gain (R : ℝ) (i : BTree V) (a : ℝ) (j : BTree V) (b : ℝ) (U : Finset V) : ℝ :=
  if U = ∅ then 0 else
    min (max (near i a) (near j b))
      (route (wet U i) (wet U j) (pair R U i a) (pair R U j b) (near i a) (near j b))

def charge (R : ℝ) (i : BTree V) (a : ℝ) (j : BTree V) (b w L : ℝ) (U : Finset V) :=
  let x := near i a
  let y := near j b
  let H := min x y
  costAt (wet U i) (wet U j) x y w (potential i j H y w L) (potential j i H x w L)
    (cap i a y) (cap j b x) (gain R i a j b U)

def price (R : ℝ) (U : Finset V) : BTree V → ℝ → ℝ → ℝ
  | .tip v,w,_ => if v ∈ U then w else 0
  | .fork _ i a j b,w,L =>
    price R U i a (near j b) + price R U j b (near i a) + charge R i a j b w L U

theorem wet_join (U : Finset V) (v : V) (i j : BTree V) (a b : ℝ) :
    wet U (.fork v i a j b) ↔ wet U i ∨ wet U j := by
  simp only [wet,labels_fork,union_subset_iff,not_and_or]

theorem wet_empty (i : BTree V) : wet ∅ i := by
  intro h
  have t := h (show i.rep ∈ labels i from List.mem_toFinset.mpr i.rep_mem)
  exact notMem_empty _ t

theorem paid_empty (R : ℝ) (t : BTree V) (w L : ℝ) (h : t.Nonneg) :
    price R ∅ t w L = 0 := by
  induction t generalizing w L with
  | tip v => simp [price]
  | fork v i a j b l r =>
    obtain ⟨hi,ha,hj,hb⟩ := h
    have y := le_min (leg_nn hi ha) (leg_nn hj hb)
    have sum := add_nonneg (add_nonneg
      (add_nonneg (pot_nn i j y (near j b) w L) (pot_nn j i y (near i a) w L))
      (cap_nn hi a (near j b))) (cap_nn hj b (near i a))
    rw [price,l a _ hi,r b _ hj]
    simp only [charge,gain,costAt,plain,payout,ite_eq_left (wet_empty _),ite_true,
      max_eq_left (sub_nonpos.mpr sum),sub_zero,add_zero]

end
end DD.Late
