import Word3.Transforms

/-! Two independent contractions. One kernel sums the ordinary digit
coordinates. The other merges the direct names under a binary shift.
The auxiliary scalar table can discard invalid words and apply masks. -/
noncomputable section
namespace Word3.Contraction
open Transform

variable {X S W D E : Type} [Fintype X] [Fintype S] [Fintype W] [Fintype D] [Fintype E]
  [DecidableEq S] [DecidableEq D] {plus : D → D → D} {merge : S → S → S}

def forward (K : Kernel D E plus) (x : D → ℚ) (z : E) :=
  ∑ l, x l * K.input z l

def ordinary (plus : D → D → D) (f g : D → ℚ) (r : D) :=
  ∑ i, ∑ j, if plus i j = r then f i * g j else 0

theorem ordinary_eq (K : Kernel D E plus) (x y : D → ℚ) (r : D) :
    (∑ z, forward K x z * forward K y z * K.out r z) = ordinary plus x y r :=
  K.reduce id id x y r

def right (K : Kernel D E plus) (L : Kernel S W merge)
    (y : X → D → ℚ) (p : X → S) (w : W) (z : E) :=
  ∑ i, L.input w (p i) * forward K (y i) z

def scalar (K : Kernel D E plus) (L : Kernel S W merge)
    (t : S → D → ℚ) (w : W) (z : E) :=
  ∑ a, ∑ r, t a r * L.input w a * K.out r z

def request (plus : D → D → D) (merge : S → S → S)
    (t : S → D → ℚ) (x : D → ℚ) (y : X → D → ℚ) (p : X → S) (q : S) :=
  ∑ i, ∑ a, if merge a (p i) = q then
      ∑ r, t a r * ordinary plus x (y i) r else 0

theorem for_fixed (K : Kernel D E plus) (L : Kernel S W merge)
    (x y : D → ℚ) (t : S → D → ℚ) (w : W) (z : E) (p : S) :
    scalar K L t w z * forward K x z * (L.input w p * forward K y z) =
      ∑ a, L.input w a * L.input w p *
        ∑ r, t a r * (forward K x z * forward K y z * K.out r z) := by
  unfold scalar
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem one_word (K : Kernel D E plus) (L : Kernel S W merge)
    (x y : D → ℚ) (t : S → D → ℚ) (p q : S) :
    (∑ w, (∑ z, scalar K L t w z * forward K x z * (L.input w p * forward K y z)) *
      L.out q w) =
      ∑ a, if merge a p = q then ∑ r, t a r * ordinary plus x y r else 0 := by
  simp only [for_fixed]
  have mid (w : W) :
      (∑ z, ∑ a, L.input w a * L.input w p *
        ∑ r, t a r * (forward K x z * forward K y z * K.out r z)) =
      ∑ a, L.input w a * L.input w p * ∑ r, t a r * ordinary plus x y r := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.mul_sum,Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [← Finset.mul_sum, ordinary_eq]
  simp only [mid, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  let z := ∑ r, t a r * ordinary plus x y r
  calc
    _ = (∑ w, L.input w a * L.input w p * L.out q w) * z := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro w _
      dsimp only [z]
      ring
    _ = _ := by rw [L.eqn]; simp [z, ite_mul]

theorem all_words (K : Kernel D E plus) (L : Kernel S W merge)
    (x : D → ℚ) (y : X → D → ℚ) (t : S → D → ℚ) (p : X → S) (q : S) :
    (∑ w, (∑ z, scalar K L t w z * forward K x z * right K L y p w z) *
      L.out q w) = request plus merge t x y p q := by
  have mid (w : W) :
      (∑ z, scalar K L t w z * forward K x z * right K L y p w z) =
      ∑ i, ∑ z, scalar K L t w z * forward K x z * (L.input w (p i) * forward K (y i) z) := by
    simp only [right,Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [mid]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Finset.sum_mul] using one_word K L x (y i) t (p i) q

variable {A B C H : Type} [Fintype A] [Fintype B]
abbrev Aux (H C A B S D : Type) := H → C → A → B → S → D → ℚ

def priceCell (K : Kernel D E plus) (L : Kernel S W merge) (T : Aux H C A B S D)
    (x : H → A → D → ℚ) (y : B → X → D → ℚ) (p : X → S)
    (h : H) (o : C) (w : W) :=
  ∑ a, ∑ b, ∑ z,
    scalar K L (T h o a b) w z * forward K (x h a) z * right K L (y b) p w z

def merged (plus : D → D → D) (merge : S → S → S) (T : Aux H C A B S D)
    (x : H → A → D → ℚ) (y : B → X → D → ℚ) (p : X → S)
    (h : H) (o : C) (q : S) :=
  ∑ a, ∑ b, request plus merge (T h o a b) (x h a) (y b) p q

theorem recover_all (K : Kernel D E plus) (L : Kernel S W merge) (T : Aux H C A B S D)
    (x : H → A → D → ℚ) (y : B → X → D → ℚ) (p : X → S)
    (h : H) (o : C) (q : S) :
    (∑ w, priceCell K L T x y p h o w * L.out q w) =
      merged plus merge T x y p h o q := by
  unfold priceCell merged
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simpa only [Finset.sum_mul] using all_words K L (x h a) (y b) (T h o a b) p q

def entry (K : Kernel D E plus) (L : Kernel S W merge) (T : Aux H C A B S D)
    [DecidableEq H] [DecidableEq E] [DecidableEq W]
    (i : H × A × E) (j : H × C × W) (k : B × E × W) : ℚ :=
  if i.1 = j.1 ∧ i.2.2 = k.2.1 ∧ j.2.2 = k.2.2 then
    scalar K L (T j.1 j.2.1 i.2.1 k.1) j.2.2 i.2.2 else 0

theorem weighted [Fintype H] [DecidableEq H] [DecidableEq E] [DecidableEq W]
    (K : Kernel D E plus) (L : Kernel S W merge) (T : Aux H C A B S D)
    (x : H → A → D → ℚ) (y : B → X → D → ℚ) (p : X → S)
    (h : H) (o : C) (w : W) :
    (∑ i, ∑ k, entry K L T i (h,o,w) k *
       forward K (x i.1 i.2.1) i.2.2 * right K L (y k.1) p k.2.2 k.2.1)
       = priceCell K L T x y p h o w := by
  simp only [Fintype.sum_prod_type, entry, ite_and, ite_mul, zero_mul,
    ← Finset.ite_sum_zero, Fintype.sum_ite_eq, Fintype.sum_ite_eq']
  unfold priceCell
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

end Word3.Contraction
