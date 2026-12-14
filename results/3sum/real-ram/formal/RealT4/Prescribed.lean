import RealT4.APCost

/-!
Specified sparse matrix product in the exact additive real RAM.
The sums here define the mathematical output. The uniform program is AP.multiply.
-/
namespace RealT4.AP
open RealT4.Machine

def leftEntry (X : List Left) (i s a : ℕ) : ℤ :=
  total X (fun x => if x.1=i ∧ x.2.1=s ∧ x.2.2.1=a then x.2.2.2 else 0)
def rightEntry (Y : List Right) (s j : ℕ) : ℤ :=
  total Y (fun y => if y.1=s ∧ y.2.1=j then y.2.2 else 0)
def entry (u : ℕ) (X : List Left) (Y : List Right) (t : Ask) (a : ℕ) : ℤ :=
  ∑ s ∈ Finset.range (lim u+1), leftEntry X t.1 s a * rightEntry Y s t.2

def product (u K : ℕ) (X : List Left) (Y : List Right) (Q : List Ask) : List (List ℤ) :=
  Q.map (fun t => (List.range K).map (entry u X Y t))

theorem one_left (u : ℕ) (x : Left) (Y : List Right) (t : Ask) (a : ℕ)
    (hs : x.2.1 ≤ lim u) :
    (∑ s ∈ Finset.range (lim u+1),
      (if x.1=t.1 ∧ x.2.1=s ∧ x.2.2.1=a then x.2.2.2 else 0) * rightEntry Y s t.2)
    = total Y (fun y => if x.1=t.1 ∧ x.2.2.1=a then wt x y (t.1,t.2,0) else 0) := by
  by_cases hh : x.1=t.1 ∧ x.2.2.1=a
  · have he : x.2.1 ∈ Finset.range (lim u+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hs)
    simp only [hh.1,hh.2,and_true,true_and,ite_mul,zero_mul]
    rw [Finset.sum_ite_eq,ite_eq_left he]
    unfold rightEntry total
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    simp [wt,eq_comm, mul_ite]
  · have he : ∀ s, ¬(x.1=t.1 ∧ x.2.1=s ∧ x.2.2.1=a) :=
      fun _ h => hh ⟨h.1,h.2.2⟩
    simp [he,hh,total_zero (xs:=Y) (f:=fun _ => (0:ℤ)) (by simp)]

theorem entry_eq (u : ℕ) (X : List Left) (Y : List Right) (t : Ask) (a : ℕ)
    (hs : ∀ x ∈ X, x.2.1 ≤ lim u) :
    entry u X Y t a = rawAnswer X Y t a := by
  induction X with
  | nil => simp [entry,leftEntry,rawAnswer,answer]
  | cons x xs ih =>
    have hi := ih (fun x hx => hs x (by simp [hx]))
    unfold entry rawAnswer answer leftEntry at hi ⊢
    simp only [total_cons,add_mul,Finset.sum_add_distrib]
    rw [one_left u x Y t a (hs x (by simp)),hi]

variable {u K : ℕ} {X : List Left} {Y : List Right} {Q : List Ask}

theorem RawOK.outputs (s : RawOK u K X Y Q) : AP.outputs K X Y Q = product u K X Y Q := by
  have he : ∀ t, entry u X Y t = rawAnswer X Y t :=
    fun t => funext (fun a => entry_eq _ _ _ t a (fun x hx => (s.xf x hx).2.1))
  simp only [AP.outputs,product,he]

/-- One finite program for all parameter choices, input signs and request lists.
u bounds source fields in binary. Constants do not depend on u or on the data. -/
theorem prescribed (s : RawOK u K X Y Q) {δ : ℝ} (hδ : 0 < δ) :
    Runs (cap u) multiply ((u,K,δ),Q,Y,X) (product u K X Y Q)
      (300000*(X.length+Y.length+K*Q.length*slack Q.length^5+1)*(u+1)^2) ∧
    run multiply ((u,K,δ),Q,Y,X) = product u K X Y Q ∧
    InputOK (cap u) ((u,K,δ),Q,Y,X) ∧ InputOK (cap u) (product u K X Y Q) ∧
    cap u < 2^(10*u+30) ∧
    ∃ I H : Heap, Sound (cap u) I ∧ Sound (cap u) H ∧
      Ext I H (mainBound u X.length Y.length Q.length K) ∧
      Has I (pack ((u,K,δ),Q,Y,X)) ∧ Has H (pack (product u K X Y Q)) ∧
      H.next ≤ footprint u X.length Y.length Q.length K ∧ H.next < 2^(10*u+30) := by
  rw [← s.outputs]; exact s.certified hδ

theorem read_prescribed (s : RawOK u K X Y Q) {δ : ℝ} (hδ : 0 < δ)
    {i a : ℕ} (hi : i < Q.length) (ha : a < K) :
    ((run multiply ((u,K,δ),Q,Y,X))[i]?.bind (fun l => l[a]?)) = some (entry u X Y Q[i] a) := by
  rw [(prescribed s hδ).2.1,product,List.getElem?_map,List.getElem?_eq_getElem hi]
  simp [List.getElem?_map,List.getElem?_range ha]

end RealT4.AP
