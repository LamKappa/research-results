import Candidate.Offline2087.BatchRent
namespace Offline2087.Rent
open OnlineRTSP OnlineRTSP.Network Quota

namespace Ground
variable {V : Type} [DecidableEq V] {a : Ground V} {p : Marking V} {t u : Rat}
    {k x y : V} {e : Edge V} {s : Payment V} {l : List (Payment V)} {c : Circle.Cell}


def inherited (a : Ground V) (p : Marking V) (t : Rat) (s : V → Bool) :=
  ∀ x y, s x=true → y∈a.xs → a.height y≤t →
    p.label (a.near x)=p.label (a.near y) → s y=true

structure File (a : Ground V) (p : Marking V) (t : Rat) (l : List (Payment V)) : Prop where
  family : Laminar l
  legal : ∀ s∈l, a.Legal s
  reaches : ∀ s∈l, a.inherited p t s.side
  load : ∀ e, Within a.xs e → 2*Rent.load l e ≤ a.room e t

theorem through (m : s∈a.span p t u) (h : t<u) : a.inherited p t s.side := by
  obtain ⟨c,b,k,_,rfl⟩ := span_mem.mp m
  have z := (Circle.range h b).1
  intro x y w i d q
  simp only [event,sector,decide_eq_true_eq] at w ⊢;grind

theorem pooled (a : Ground V) (p : Marking V) (t u : Rat) : Laminar (a.span p t u) := by
  intro s m w b
  obtain ⟨c,_,k,_,rfl⟩ := span_mem.mp m
  obtain ⟨d,_,j,_,rfl⟩ := span_mem.mp b
  rintro ⟨v,q,r⟩
  simp only [event,sector,decide_eq_true_eq] at q r
  by_cases pos : c.1 ≤ d.1
  · left;intro x y;simp only [event,sector,decide_eq_true_eq] at y ⊢;grind
  · right;intro x y;simp only [event,sector,decide_eq_true_eq] at y ⊢;grind

theorem joined {q : Marking V} {v : Payment V}
    (h : t<u) (start : s∈a.span p t u)
    (merge : ∀ x y, p.label x=p.label y → q.label x=q.label y)
    (end₀ : a.inherited q u v.side) : Nested s.side v.side := by
  obtain ⟨c,m,k,_,rfl⟩ := span_mem.mp start
  have z := Circle.range h m
  rintro ⟨x,j,r⟩
  left;intro y b
  simp only [event,sector,decide_eq_true_eq] at j b
  exact end₀ x y r b.1 (Rat.le_trans b.2.1 (by grind))
    (merge _ _ (j.2.2.trans b.2.2.symm))

theorem combined {q : Marking V} (h : t<u)
    (merge : ∀ x y, p.label x=p.label y → q.label x=q.label y)
    (k : a.File q u l) : Laminar (a.span p t u++l) := by
  intro v m w n
  rcases List.mem_append.mp m with m|m <;> rcases List.mem_append.mp n with n|n
  · exact pooled _ _ _ _ _ m _ n
  · exact joined h m merge (k.reaches _ n)
  · exact (joined h n merge (k.reaches _ m)).flip
  · exact k.family _ m _ n

theorem File.back {q : Marking V} (k : a.File q u l) (h : t≤u)
    (merge : ∀ x y, p.label x=p.label y → q.label x=q.label y)
    (m : s∈l) : a.inherited p t s.side :=
  fun x y x₀ y₀ v r => k.reaches _ m x y x₀ y₀ (Rat.le_trans v h) (merge _ _ r)

theorem File.push {q : Marking V} (k : a.File q u l) (h : a.Sound)
    (r : Recognized a.W [a.root] a.root p) (origin : t∈a.support) (pos : 0≤t)
    (lt : t<u) (sep : a.separated p u)
    (merge : ∀ x y, p.label x=p.label y → q.label x=q.label y) :
    a.File p t (a.span p t u++l) := by
  refine ⟨combined lt merge k,?_,?_,?_⟩
  · intro s m;rcases List.mem_append.mp m with v|v
    · exact span_legal h r origin pos lt sep v
    · exact k.legal _ v
  · intro s m;rcases List.mem_append.mp m with v|v
    · exact through v lt
    · exact k.back (Rat.le_of_lt lt) merge v
  · intro e v
    have q := load_span h pos lt sep r.distinct v
    have b := k.load e v
    rw [add_load];grind
end Ground
end Offline2087.Rent
