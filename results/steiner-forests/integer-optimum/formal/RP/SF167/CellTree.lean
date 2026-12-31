import RP.SF167.OfferRows
namespace R67.Matrix
noncomputable section
open Finset
open scoped Classical
variable {V E D X Y : Type} [DecidableEq D] [QCode V] [QCode E] [QCode D]

open Form
variable [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype D]
    (g : Net V E D) {P : Finset E} {z : Values E D} {es : List E} {n : ℕ}
    {a : Front E D} {M : Market E D} {f : D → E → ℚ} {x : E → ℚ}

variable (a : Front E D) (es : List E)


def subtree : ℕ → Finset E → Rows (Id E D)
  | 0,P => supports g P
  | n+1,P =>
    supports g P ++ ((limits g es P ++ control g a es P) ++
      each univ (fun i : Slot => gate g a es P i ++
        renamed (Id.child i) (subtree n (booked g a es P i))))

omit [DecidableEq D] in
theorem unfold_node :
    holds (subtree g a es (n+1) P) z ↔ Valid g P (edges z) (flows z) ∧
    ((∀ i, 0 ≤ refund g es P z i ∧ refund g es P z i ≤ refundCap*LP.y g es P i) ∧
      constrains g a es P (edges z) (refund g es P z) (z .top)) ∧
    ∀ i : Slot, ((∀ j, edges (z ∘ Id.child i) j ≤ edges z j) ∧
      g.value (edges (z ∘ Id.child i)) + (∑ j ∈ (LP.ticket a g es P i).claim, refund g es P z j)
        ≤ g.value (edges z)) ∧ holds (subtree g a es n (LP.child a g es P i)) (z ∘ Id.child i) := by
  rw [subtree]
  simp only [both,every,mem_univ,true_implies,supports_eq,limits_eq,control_eq,
    gate_eq,rename_ok,booked_eq]

def address (root x : E → ℚ) (f : D → E → ℚ) (w : Mask D → ℚ) (l : ℚ)
    (kid : Slot → Values E D) : Values E D
  | .original i => root i
  | .edge i => x i
  | .flow d i => f d i
  | .top => l
  | .refund i => w i
  | .child j i => kid j i

def original (z : Values E D) (i : E) := z (.original i)

omit [DecidableEq D] [QCode V] [QCode E] [QCode D] in
theorem address_eq (root x : E → ℚ) (f : D → E → ℚ) {w : Mask D → ℚ} (l : ℚ)
    (kid : Slot → Values E D) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ refundCap*LP.y g es P i) :
    refund g es P (address root x f w l kid) = w := by
  funext i
  rw [refund]
  split
  · rfl
  next h =>
    have h1 := le_of_not_gt (mt (available g es).mpr h)
    exact le_antisymm (hw _).1 ((hw i).2.trans (mul_nonpos_of_nonneg_of_nonpos ref_pos.le h1))

omit [DecidableEq D] in
theorem sound (n : ℕ) (P : Finset E) (z : Values E D)
    (h : holds (subtree g a es n P) z) : LP.lift a g es n P (edges z) := by
  induction n generalizing P z with
  | zero => exact (valid_equiv g).mpr ⟨_,(supports_eq g).mp h⟩
  | succ n ih =>
    obtain ⟨hv,⟨hb,hc⟩,he⟩ := (unfold_node g a es).mp h
    refine ⟨(valid_equiv g).mpr ⟨_,hv⟩,refund g es P z,⟨hb,_,hc⟩,?_⟩
    intro i
    obtain ⟨⟨hs,hr⟩,hh⟩ := he i
    exact ⟨_,hs,hr,ih _ _ hh⟩

omit [DecidableEq D] in
theorem complete (n : ℕ) (P : Finset E) (x root : E → ℚ)
    (h : LP.lift a g es n P x) : ∃ z, original z=root ∧ edges z=x ∧
      holds (subtree g a es n P) z := by
  induction n generalizing P x with
  | zero =>
    obtain ⟨f,hf⟩ := (valid_equiv g).mp h
    exact ⟨address root x f 0 0 0,rfl,rfl,(supports_eq g).mpr hf⟩
  | succ n ih =>
    rw [LP.lift] at h
    obtain ⟨hs,w,⟨hb,l,hl⟩,ch⟩ := h
    obtain ⟨f,hf⟩ := (valid_equiv g).mp hs
    choose y hy using ch
    choose kid hk using fun i => ih _ _ (hy i).2.2
    refine ⟨address root x f w l kid,rfl,rfl,(unfold_node g a es).mpr ?_⟩
    rw [address_eq _ es root x f l kid hb]
    refine ⟨hf,⟨hb,hl⟩,?_⟩
    intro i
    change ((∀ j, edges (kid i) j ≤ x j) ∧
      g.value (edges (kid i)) + (∑ j ∈ (LP.ticket a g es P i).claim, w j) ≤ g.value x) ∧
      holds _ (kid i)
    rw [(hk i).2.1]
    exact ⟨⟨(hy i).1,(hy i).2.1⟩,(hk i).2.2⟩
end
end R67.Matrix
