import RP.SF165.Rate.Graph.Odd
import RP.SF165.Rate.Graph.Glue

/-! A tight odd cut is used exactly once in every positive sample. Its
crossing edge therefore has a uniquely specified distribution. -/
namespace R65.Rate.Graph
open R67 Finset
noncomputable section
open scoped Classical
variable {E : Type} [DecidableEq E]
  {A : Finset E} {p : Law (E → Bit)} {y : E → ℚ}

def Only (A : Finset E) (c : E → Bit) :=
  ∃ j ∈ A, ∀ i ∈ A, c i = if j=i then 1 else 0

theorem only_of_unit {c : E → Bit} (he : ∑ i ∈ A, oneBit (c i) = 1) :
    Only A c := by
  have h : (A.filter fun i => c i ≠ 0).card = 1 := by
    have e : ((A.filter fun i => c i ≠ 0).card:ℚ) = ∑ i ∈ A, oneBit (c i) := by
      rw [← sum_boole]
      exact sum_congr rfl fun i _ => by by_cases hi : c i=0 <;> simp [hi,oneBit]
    exact_mod_cast e.trans he
  obtain ⟨j,hj⟩ := card_eq_one.mp h
  have hm := mem_filter.mp (hj.symm ▸ mem_singleton_self j : j ∈ A.filter fun i => c i ≠ 0)
  refine ⟨j,hm.1,?_⟩
  intro i hi
  split
  next he => subst i; exact (bit_cases _).resolve_left hm.2
  next he =>
    by_contra hn
    have hp : i ∈ A.filter fun i => c i ≠ 0 := mem_filter.mpr ⟨hi,hn⟩
    exact he (mem_singleton.mp (hj ▸ hp)).symm

def selected (A : Finset E) (d : E) (c : E → Bit) :=
  if h : Only A c then Classical.choose h else d

theorem selected_ok {c : E → Bit} (hd : Only A c) (d : E) :
    selected A d c ∈ A ∧ ∀ i ∈ A, c i = if selected A d c=i then 1 else 0 := by
  rw [selected,dite_eq_left hd]
  exact Classical.choose_spec hd

def TightOn (p : Law (E → Bit)) (A : Finset E) (y : E → ℚ) :=
  p.Supports (Only A) ∧ ∀ i ∈ A, p.avg (fun c => oneBit (c i)) = y i

theorem tight_on (he : ∑ i ∈ A, y i = 1)
    (h₁ : p.Supports (fun c => ∑ i ∈ A, c i = 1))
    (h₂ : ∀ i, p.avg (fun c => oneBit (c i)) ≤ y i) : TightOn p A y := by
  have hl : p.Supports (fun c => 1 ≤ ∑ i ∈ A, oneBit (c i)) :=
    fun i hi => Ends.odd_at_least (h₁ i hi)
  have hu : p.avg (fun c => ∑ i ∈ A, oneBit (c i)) ≤ 1 := by
    rw [p.sums]
    exact (sum_le_sum fun i _ => h₂ i).trans_eq he
  have heq := p.pins _ hl hu
  refine ⟨fun i hi => only_of_unit (heq i hi),?_⟩
  intro i hi
  by_contra hn
  have hm := sum_lt_sum (s:=A) (fun j _ => h₂ j)
    ⟨i,hi,(h₂ i).lt_of_ne hn⟩
  rw [he] at hm
  have ht := p.congr heq
  rw [p.sums,p.const] at ht
  exact hm.ne ht

theorem TightOn.law (h : TightOn p A y) (d : E) (i : E) :
    p.bucket (selected A d) i = if i ∈ A then y i else 0 := by
  by_cases he : i ∈ A
  · rw [ite_eq_left he,← h.2 i he]
    apply p.congr
    intro j hj
    rw [(selected_ok (h.1 j hj) d).2 i he]
    split <;> simp [oneBit]
  rw [ite_eq_right he,← p.const 0]
  apply p.congr
  intro j hj
  exact ite_eq_right (fun e : selected A d (p.out j) = i => he (e ▸ (selected_ok (h.1 j hj) d).1))

theorem couple_tight {q : Law (E → Bit)} (h : TightOn p A y)
    (g : TightOn q A y) (d : E) :
    ∃ u : Law ((E → Bit) × (E → Bit)),
      (∀ f, u.avg (fun x => f x.1) = p.avg f) ∧
      (∀ f, u.avg (fun x => f x.2) = q.avg f) ∧
      ∀ P Q, p.Supports P → q.Supports Q →
        u.Supports (fun x => P x.1 ∧ Q x.2 ∧ ∀ i ∈ A,x.1 i=x.2 i) := by
  have he : p.bucket (selected A d) = q.bucket (selected A d) :=
    funext fun i => (h.law d i).trans (g.law d i).symm
  refine ⟨p.couple q _ _ he,p.couple_fst q _ _ he,p.couple_snd q _ _ he,?_⟩
  intro P Q hp hq ij hw
  obtain ⟨h₁,h₂,eq⟩ := Law.coupling_good p q (selected A d) (selected A d)
    (i:=ij.1) (j:=ij.2) hw
  refine ⟨hp ij.1 h₁,hq ij.2 h₂,?_⟩
  intro i hi
  exact ((selected_ok (h.1 ij.1 h₁) d).2 i hi).trans
    ((congrArg (fun j => if j=i then (1:Bit) else 0) eq).trans
      ((selected_ok (g.1 ij.2 h₂) d).2 i hi).symm)

end
end R65.Rate.Graph
