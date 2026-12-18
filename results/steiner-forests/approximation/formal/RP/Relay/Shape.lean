import RP.Relay.Constants

namespace Relay
open Segment

def strictSegment (t : Segment) : Bool := decide (0 ≤ t.a ∧ t.a < t.c ∧ t.c ≤ 2)
def connected : List Segment → ℚ → ℚ → Bool
  | [], a, b => decide (a=b)
  | l :: ls, a, b => strictSegment l && decide (l.a=a) && connected ls l.c b

theorem lines : connected segments 0 2 = true := by decide +kernel

theorem includes {ls : List Segment} {a b x : ℚ}
    (hv : connected ls a b = true) (hne : ls ≠ []) (ha : a ≤ x) (hb : x ≤ b) :
    ∃ l ∈ ls, l.a ≤ x ∧ x ≤ l.c := by
  induction ls generalizing a with
  | nil => exact (hne rfl).elim
  | cons i is ih =>
    simp only [connected,Bool.and_eq_true,decide_eq_true_eq] at hv
    rcases le_total x i.c with e|e
    · exact ⟨i,List.mem_cons_self,by rwa [hv.1.2],e⟩
    · by_cases h : is = []
      · subst is
        simp only [connected,decide_eq_true_eq] at hv
        exact ⟨i,List.mem_cons_self,by rwa [hv.1.2],by rw [hv.2]; exact hb⟩
      obtain ⟨l,hl,h₁,h₂⟩ := ih hv.2 h e
      exact ⟨l,List.mem_cons_of_mem _ hl,h₁,h₂⟩

theorem ordered {ls : List Segment} {a b : ℚ} {l : Segment}
    (hv : connected ls a b = true) (hm : l ∈ ls) :
    0 ≤ l.a ∧ l.a < l.c ∧ l.c ≤ 2 := by
  induction ls generalizing a with
  | nil => simp at hm
  | cons j js ih =>
    simp only [connected,Bool.and_eq_true,strictSegment,decide_eq_true_eq] at hv
    rcases List.mem_cons.mp hm with h|h
    · subst l; exact hv.1.1
    · exact ih hv.2 h

structure Quad where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

def Quad.eval (q : Quad) (x y : ℚ) := q.a*x^2+q.b*x+q.c+x*y*q.d
def Quad.middle (q : Quad) (l : Segment) :=
  2*q.eval (l.mixX (1/2)) (l.mixY (1/2)) -
    (q.eval l.a l.b + q.eval l.c l.d)/2
def Quad.good (q : Quad) (l : Segment) : Bool :=
  decide (0 ≤ q.eval l.a l.b ∧ 0 ≤ q.middle l ∧ 0 ≤ q.eval l.c l.d)

theorem Quad.expand (q : Quad) (l : Segment) (t : ℚ) :
    q.eval (l.mixX t) (l.mixY t) =
     (1-t)^2*q.eval l.a l.b + 2*t*(1-t)*q.middle l + t^2*q.eval l.c l.d := by
  unfold middle eval mixX mixY
  ring

theorem Quad.holds {q : Quad} {l : Segment} {t : ℚ} (hg : q.good l)
    (ha : 0 ≤ t) (hb : t ≤ 1) : 0 ≤ q.eval (l.mixX t) (l.mixY t) := by
  simp only [good,decide_eq_true_eq] at hg
  rcases hg with ⟨h₁,h₂,h₃⟩
  rw [q.expand]
  have : 0 ≤ 1-t := sub_nonneg.mpr hb
  positivity

def qa : Quad := ⟨0,-μ-k, 2*μ - (2*A-k-μ)^2/(4*L),1⟩

def a0 := 2*A-k-μ-p*V-4*p*h
def a1 := 3*p*h
def c2 := L+2*p*h
def qb : Quad := ⟨p*h-a1^2/(4*c2),-k-μ-p*V-2*p*h-2*a0*a1/(4*c2),
   2*(μ+p*V)-a0^2/(4*c2),1⟩

theorem qa_valid : slopes.all qa.good := by decide +kernel
theorem qb_valid : slopes.all qb.good := by decide +kernel

theorem qa_eq (x y : ℚ) :
    qa.eval x y = μ*(2-x)-(2*A-k-μ)^2/(4*L)-(k-y)*x := by
  unfold qa Quad.eval
  ring

theorem qb_eq (x y : ℚ) :
    qb.eval x y = (μ+p*V-p*h*x)*(2-x)-
      (2*A-k-(μ+p*V-p*h*x)-2*p*h*(2-x))^2/(4*c2)-(k-y)*x := by
  unfold qb Quad.eval a0 a1
  ring

theorem ramp_sign {l : Segment} (hl : l ∈ slopes) {x : ℚ} (ha : l.a ≤ x) (hb : x ≤ l.c) :
    0 ≤ qa.eval x (l.atX x) ∧ 0 ≤ qb.eval x (l.atX x) := by
  have hm : l ∈ segments := List.mem_append_left _ hl
  obtain ⟨t,ht,hu,hx,hy⟩ := mix_spec l (ordered lines hm).2.1 x ha hb
  rw [←hy,←hx]
  exact ⟨Quad.holds (List.all_eq_true.mp qa_valid _ hl) ht hu,
    Quad.holds (List.all_eq_true.mp qb_valid _ hl) ht hu⟩

end Relay

