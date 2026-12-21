import Word3.StreamLaunch

/-!
Four compact passes: left input basis, right input basis, auxiliary tensor,
and compact output basis. Their physical rank windows all start at the same
address. Only one window is charged. Descriptors occupy words 29 through 60.
-/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {i j a b c o R d F N s g p q z k L H : ℕ} {m n : Store}

structure Chain (i j a b c o R : ℕ) where
  first : Spec i i a a
  second : Spec j j b b
  core : Spec a b c R
  last : Spec c c o c

structure Ports where
  work : ℕ
  srcA : ℕ
  srcB : ℕ
  midA : ℕ
  midB : ℕ
  midC : ℕ
  dst : ℕ

structure Allocation (s i j a b c o R d F : ℕ) (P : Ports) : Prop where
  header : 61 ≤ P.work
  window : P.work + 3*R^d ≤ P.srcA
  srcA : P.srcA+F*i^d ≤ P.srcB
  srcB : P.srcB+F*j^d ≤ P.midA
  midA : P.midA+F*a^d ≤ P.midB
  midB : P.midB+F*b^d ≤ P.midC
  midC : P.midC+F*c^d ≤ P.dst
  result : P.dst+F*o^d ≤ s

structure Descriptors (P : Ports) (a b c R d F : ℕ) (m : Store) : Prop where
  first : Descriptor 29 a d F P.work P.srcA P.srcA P.midA m
  second : Descriptor 37 b d F P.work P.srcB P.srcB P.midB m
  core : Descriptor 45 R d F P.work P.midA P.midB P.midC m
  last : Descriptor 53 c d F P.work P.midC P.midC P.dst m

def locations (i j a b c R d F : ℕ) : Ports :=
  let s₀ := 61+3*R^d
  let s₁ := s₀+F*i^d
  let s₂ := s₁+F*j^d
  let s₃ := s₂+F*a^d
  let s₄ := s₃+F*b^d
  let s₅ := s₄+F*c^d
  ⟨61,s₀,s₁,s₂,s₃,s₄,s₅⟩

def chainSpace (i j a b c o R d F : ℕ) :=
  61+3*R^d + F*(i^d+j^d+a^d+b^d+c^d+o^d)

theorem locations_ok (i j a b c o R d F : ℕ) :
    Allocation (chainSpace i j a b c o R d F) i j a b c o R d F
      (locations i j a b c R d F) := by
  constructor <;> simp only [locations, chainSpace] <;> first | exact le_rfl | ring_nf; exact le_rfl

def Chain.value (T : Chain i j a b c o R) (x : Vec i d) (y : Vec j d) :=
  let l := T.first.value x x
  let r := T.second.value y y
  let z := T.core.value l r
  T.last.value z z

def Chain.code (T : Chain i j a b c o R) :=
  Code.seq (T.first.launch 29) (.seq (T.second.launch 37)
    (.seq (T.core.launch 45) (T.last.launch 53)))

def Chain.ticks (T : Chain i j a b c o R) (d F : ℕ) :=
  T.first.ticks d F + T.second.ticks d F + T.core.ticks d F + T.last.ticks d F + 555

def Chain.midExp (T : Chain i j a b c o R) (t u v : ℕ) :=
  T.core.mode.outExp t (T.first.mode.outExp t u u) (T.second.mode.outExp t v v)

def Chain.width (T : Chain i j a b c o R) (t f u v : ℕ) :=
  let x := T.first.mode.outExp t u u
  let y := T.second.mode.outExp t v v
  let z := T.midExp t u v
  7+t+f+bits T.code.size + T.first.width t f u u + T.second.width t f v v +
    T.core.width t f x y + T.last.width t f z z

variable {P : Ports}

theorem Descriptors.move (h : Descriptors P a b c R d F m)
    (he : ∀ i, 29 ≤ i → i < 61 → n i = m i) : Descriptors P a b c R d F n :=
  ⟨h.first.move (fun _ hi hj => he _ (by omega) (by omega)),
    h.second.move (fun _ hi hj => he _ (by omega) (by omega)),
    h.core.move (fun _ hi hj => he _ (by omega) (by omega)),
    h.last.move (fun _ hi hj => he _ (by omega) (by omega))⟩

theorem Guard.descriptors {r : ℕ} (hf : Guard P.work r z L m n)
    (hlo : 61 ≤ P.work) (hz : 61 ≤ z) (h : Descriptors P a b c R d F m) :
    Descriptors P a b c R d F n := by
  apply h.move
  exact fun i hi hj => hf i hi (.inl (by omega)) (.inl (by omega))

theorem Guard.previous {r : ℕ} (hf : Guard g r z L m n)
    (hg : 29 ≤ g) (hp : g+3*r ≤ p) (hz : p+F*a^d ≤ z)
    {x : Fin F → Vec a d} (hx : Slab m p x) : Slab n p x := by
  intro i
  apply (hx i).move
  intro j hj
  have := block_lt i.isLt hj
  exact hf _ (by omega) (.inr (by omega)) (.inl (by omega))

theorem Allocation.layouts (h : Allocation s i j a b c o R d F P)
    (ha : a^d ≤ R^d) (hb : b^d ≤ R^d) (hc : c^d ≤ R^d) :
    Layout s P.work P.srcA P.srcA P.midA i i a a d F ∧
    Layout s P.work P.srcB P.srcB P.midB j j b b d F ∧
    Layout s P.work P.midA P.midB P.midC a b c R d F ∧
    Layout s P.work P.midC P.midC P.dst c c o c d F := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  refine ⟨?_,?_,?_,?_⟩ <;> constructor <;>
    first | (unfold Buffer; omega) | (unfold Above boundary; omega) | (unfold Far; omega)

theorem Chain.legs (T : Chain i j a b c o R) (d : ℕ) :
    a^d ≤ R^d ∧ b^d ≤ R^d ∧ c^d ≤ R^d :=
  ⟨Nat.pow_le_pow_left (radix_le T.core.left) d,
    Nat.pow_le_pow_left (radix_le T.core.right) d,
    Nat.pow_le_pow_left (radix_le T.core.result) d⟩

theorem Chain.space_bound (T : Chain i j a b c o R) {K : ℕ}
    (ha : a ≤ K) (hb : b ≤ K) (hc : c ≤ K) (d F : ℕ) :
    chainSpace i j a b c o R d F ≤ 61 + 3*R^d + 6*F*K^d := by
  have h₁ := Nat.pow_le_pow_left ha d
  have h₂ := Nat.pow_le_pow_left hb d
  have h₃ := Nat.pow_le_pow_left hc d
  have h₄ := Nat.pow_le_pow_left ((radix_le T.first.left).trans ha) d
  have h₅ := Nat.pow_le_pow_left ((radix_le T.second.left).trans hb) d
  have h₆ := Nat.pow_le_pow_left ((radix_le T.last.result).trans hc) d
  rw [chainSpace, show 6*F*K^d = F*(6*K^d) by ring]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem Chain.capacity (T : Chain i j a b c o R) {t f u v : ℕ} (hN : 2 ≤ N)
    (hlen : R^d ≤ N^t) (hF : F ≤ N^f) :
    chainSpace i j a b c o R d F ≤ N^T.width t f u v := by
  have ht := T.space_bound (radix_le T.core.left) (radix_le T.core.right)
    (radix_le T.core.result) d F
  apply ht.trans
  have h₁ : 1 ≤ N^(t+f) := Nat.one_le_pow _ _ (by omega)
  have h₂ : R^d ≤ N^(t+f) := hlen.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h₃ : F*R^d ≤ N^(t+f) := by
    rw [Nat.pow_add,Nat.mul_comm]; exact Nat.mul_le_mul hlen hF
  apply le_trans _ (Nat.pow_le_pow_right (by omega) (show 7+(t+f) ≤ T.width t f u v by
    simp only [Chain.width]; omega))
  have hmax := Nat.mul_le_mul_right (N^(t+f)) (Nat.pow_le_pow_left hN 7)
  rw [Nat.pow_add N 7, Nat.mul_assoc 6 F]
  omega

end Word3.Stream
