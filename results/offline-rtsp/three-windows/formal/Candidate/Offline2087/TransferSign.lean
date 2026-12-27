import Candidate.Offline2087.Bracket

namespace Offline2087.Growth
open OnlineRTSP

/-! Projection from an ordinary trial to an endpoint of its open chamber.
A strict comparison may become a tie there. It cannot reverse. -/
structure Gap (F : Nat) (a b : Rat) : Prop where
  seed : ¬SmallPoint F a
  clear : ∀ x, (a<x ∧ x<b) ∨ (b<x ∧ x<a) → ¬SmallPoint F x

theorem shared_limit {F : Nat} {a b : Rat} (h : a < b)
    (u : ¬SmallPoint F a) (v : ¬SmallPoint F b)
    (unique : ∀ x y, SmallPoint F x → SmallPoint F y → a ≤ x ∧ x ≤ b → a ≤ y ∧ y ≤ b → x=y) :
    ∃ t, a<t ∧ t<b ∧ Gap F a t ∧ Gap F b t := by
  by_cases p : ∃ t, SmallPoint F t ∧ a ≤ t ∧ t ≤ b
  · obtain ⟨t,k,e,l⟩ := p
    have t₀ : a<t := by have : t≠a := fun z => u (z ▸ k);grind
    have t₁ : t<b := by have : t≠b := fun z => v (z ▸ k);grind
    have forced := fun x (c : SmallPoint F x) (y : a≤x ∧ x≤b) => unique x t c k y ⟨e,l⟩
    exact ⟨t,t₀,t₁,⟨u,fun x r m => by have := forced x m (by grind);grind⟩,
      ⟨v,fun x r m => by have := forced x m (by grind);grind⟩⟩
  · exact ⟨(a+b)/2,by grind,by grind,⟨u,fun x r m => p ⟨x,m,by grind⟩⟩,
      ⟨v,fun x r m => p ⟨x,m,by grind⟩⟩⟩

structure Test (E : Type) where
  l : List E
  c : E → Rat
  B : Nat
  D : Nat
  positive : 0 < D
  encoded : ExactAt l c D
  size : 0 < B
  ind : Independent l c B

namespace Test
variable {E : Type} (T : Test E)
def height := T.D*T.B
variable {T} {a b : Rat} {f : Line E} {n : Nat} {S : List E}
    {g : Curve} {B : Nat}

theorem zero_line (gap : Gap T.height a b) (small : f.Short T.B)
    (eq : f.eval T.l T.c a=0) : ∀ t, f.eval T.l T.c t=0 := by
  have h : f.a=0 := by
    by_cases p : f.a=0
    · exact p
    · exact False.elim (gap.seed (critical_denominator T.encoded T.positive small eq p))
  intro t
  unfold Line.eval at *
  rw [h,Rat.intCast_zero,Rat.zero_mul] at eq ⊢
  exact eq

theorem protects (gap : Gap T.height a b) (small : f.Short T.B)
    (neg : f.eval T.l T.c a≤0) : f.eval T.l T.c b≤0 := by
  by_cases z : f.eval T.l T.c a=0
  · rw [zero_line gap small z b];exact Rat.le_refl
  by_cases h : f.eval T.l T.c b≤0
  · exact h
  have assm : 0 < f.eval T.l T.c b := by grind
  have u : f.eval T.l T.c a < 0 := by grind
  by_cases d : a<b
  · obtain ⟨x,k,l,t,r⟩ := crosses_root d u (Rat.le_of_lt assm)
    have q := critical_denominator T.encoded T.positive small t r
    have p : x≠b := by intro y;subst x;grind
    exact False.elim (gap.clear x (.inl ⟨k,by grind⟩) q)
  · have d' : b<a := by by_cases e : a=b;subst a;grind;grind
    have eq (t : Rat) : (f.scale (-1)).eval T.l T.c t= -f.eval T.l T.c t := by
      rw [Line.mul_eval,Rat.intCast_neg,Rat.intCast_one];grind
    have m : (f.scale (-1)).eval T.l T.c b < 0 := by rw [eq];grind
    have k : 0 ≤ (f.scale (-1)).eval T.l T.c a := by rw [eq];grind
    obtain ⟨x,j,l,t,r⟩ := crosses_root d' m k
    have small' : (f.scale (-1)).Short T.B := (small.mul (-1)).le (by simp)
    have q := critical_denominator T.encoded T.positive small' t r
    have p : x≠a := fun e => gap.seed (e ▸ q)
    exact False.elim (gap.clear x (.inr ⟨j,by grind⟩) q)

theorem transfer (gap : Gap T.height a b) (h : Rep T.l T.c S n B g)
    (k : B ≤ T.B) (s : g a ≤ 0) : g b ≤ 0 := by
  obtain ⟨r,m,_,eq⟩ := h
  have t : 0 < ((2^n:Nat):Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  have u := Rat.mul_le_mul_of_nonneg_left s (Rat.le_of_lt t)
  rw [eq,Rat.mul_zero] at u
  apply Rat.le_of_mul_le_mul_left _ t
  rw [eq,Rat.mul_zero]
  exact protects gap (m.le k) u

theorem compare (gap : Gap T.height a b)
    {f g : Curve} {m k : Nat} (u : Rep T.l T.c S n m f)
    (v : Rep T.l T.c S n k g) (fits : m+k ≤ T.B) (s : f a ≤ g a) : f b ≤ g b := by
  have eq : f b-g b ≤ 0 := transfer (g:=fun t => f t-g t) gap (u.sub v) fits (by grind)
  grind
end Test
end Offline2087.Growth
