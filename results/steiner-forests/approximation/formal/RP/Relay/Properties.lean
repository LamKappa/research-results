import RP.Relay.GrowthSegment

namespace Relay

def residual (s e : ℚ) :=
  if exposure s ≤ s-min J e then s-min J e else 0
def paidRate (s x : ℚ) :=
  if 1 < x then max 0 (s-p*expiry x) else 0
def standard (s x e : ℚ) :=
  A+3*h*exposure s+min x 1*max 0 (L-h*(exposure s+min J e))

def single (s v : ℚ) := s-p+(J-s)*v
def double (s v : ℚ) := W+(1-v)*s
def offset (x : ℚ) := if 1 < x then expiry x else 1

def Main (s x e v : ℚ) : Prop :=
  1 < x →
    (∀ l ∈ segments, ∀ X, 1 ≤ X → X ≤ x → l.a ≤ X → X ≤ l.c →
       l.atX X+2*h*(2-X)*exposure s-h*X*min J e ≤ min (single s v) (double s v)) ∨
    k-(2*A-k)*(2-x)/x ≤ min (single s v) (double s v) ∨
    (k ≤ single s v ∧ k ≤ double s v+ω*p)

structure ValidReply (s x e : ℚ) (a : Reply) : Prop where
  bounds : a.ok
  amount : Q*(p-exposure s)+a.l*max 0 (p-paidRate s x) ≤ (J-s)*a.v
  both : s*a.v-W ≤ Q*x/2*residual s e+a.l*paidRate s x
  one : s*a.v-W ≤ 2*θ*p+Q*x/2*min (residual s e) p+a.l*min (paidRate s x) p
  margin : standard s x e ≤ min (single s a.v) (double s a.v)
  scale1 : N ≤ single s a.v - ω*(s-p)
  scale2 : N ≤ double s a.v - ω*s
  system : Main s x e a.v
  mixed : ∀ m : ℕ, m ≤ 2 → (point s x).D m ≤ W-s*a.v+J*
     ((a.v-a.t)/(5-2*(m:ℚ))+(1-offset x)*a.t)
  several : (point s x).bulk ≤ W+C-s*a.v-J*offset x*a.t
  triple : ∀ m : ℕ, m ≤ 3 → let gross := W+C-s*a.v+J*a.v/(7-2*(m:ℚ))
                    (point s x).T m ≤ gross ∧
                    (point s x).Tn m ≤ gross+s*(69/100-ω-η)

variable {s x e : ℚ} {a : Reply} {m : Method}

theorem point_money (s x : ℚ) : (point s x).money = paidRate s x := by
  simp only [Box.money,Box.f,point,paidRate,decide_eq_true_eq]
  split <;> simp_all

theorem point_grant (s x e : ℚ) :
    (point s x).grant (enable s (min J e)) (min J e) = residual s e := by
  simp [Box.grant,point,enable,residual]

theorem point_expiry (s x : ℚ) : (point s x).f = offset x := by
  simp [Box.f,point,offset]

theorem schedule {a : Reply} (b : (point s x).extra m (min J e) a) : Main s x e a.v := by
  intro hx
  cases m with
  | basic => simp [Box.extra,point,hx] at b
  | thin =>
    simp only [Box.extra,decide_eq_true_eq] at b
    exact Or.inr (Or.inr b)
  | flat =>
    simp only [Box.extra,decide_eq_true_eq] at b
    exact Or.inr (Or.inl b)
  | slope =>
    simp only [Box.extra,List.all_eq_true,decide_eq_true_eq] at b
    left
    intro l hl X h₀ h₁ h₂ h₃
    exact Box.onLine_inside (b _ hl) (max_le h₀ h₂) (le_min h₁ h₃)

theorem meets (proof : answers s x (min J e) m a) : ValidReply s x e a := by
  simp only [answers,Box.test,Bool.and_eq_true,decide_eq_true_eq] at proof
  obtain ⟨⟨b,hx⟩,mx⟩ := proof
  obtain ⟨v,_,v1,v2,v3,v4,v5,v6⟩ := b
  simp only [point_money,point_grant] at v1 v2 v3
  simp only [Box.mixed,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    decide_eq_true_eq] at mx
  obtain ⟨⟨h2,h3⟩,hp⟩ := mx
  rw [point_expiry] at hp
  refine ⟨v,v1,v2,v3,v4,v5,v6,schedule hx,?_,hp,?_⟩
  · intro j hj
    have hb := h2 j (by omega)
    unfold Box.roster at hb
    rw [point_expiry] at hb
    exact hb
  · intro j hj
    exact h3 j (by omega)

end Relay

