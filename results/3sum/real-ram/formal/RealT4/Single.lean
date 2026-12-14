import RealT4.Colour

namespace RealT4
/-- A report for target index i names two further original positions.
The single-list equation uses the negative of the third value as the target. -/
def DistinctWitness (l : List ℝ) (i : ℕ) (p : Board.Pt) :=
  p.1≠p.2 ∧ p.1≠i ∧ p.2≠i ∧
    ∃ a b c, l[p.1]?=some a ∧ l[p.2]?=some b ∧ l[i]?=some c ∧ a+b+c=0

def DistinctCorrect (l : List ℝ) (out : List Board.Answer) :=
  out.length=l.length ∧ ∀ i < l.length, ∃ r, out[i]?=some r ∧
    ((r.1=true ∧ DistinctWitness l i r.2) ∨ (r=Board.miss ∧ ¬∃ p, DistinctWitness l i p))

namespace Colour
open RealT4.Board RealT4.Ordered

def gathered (h : ℕ) (f : Paint → List Report) := (paints h).flatMap f
def answer (l : List ℝ) (h : ℕ) (f : Paint → List Report) :=
  answerList h (gathered h f) (List.range l.length)

variable {l : List ℝ} {h : ℕ} {f : Paint → List Report}
theorem member_group {t : Paint} {a : ℕ} {x : Item} :
    x ∈ group t a (label l) ↔ l[x.2]?=some x.1 ∧ colour t.1 x.2=a := by
  rw [group,List.mem_filter,label_mem,decide_eq_true_eq]

theorem sound (ok : ∀ t ∈ paints h, Reports (split (label l) t) (f t))
    {r} (hr : r ∈ gathered h f) (hy : r.2.1=true) : DistinctWitness l r.1 r.2.2 := by
  obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp hr
  obtain ⟨c,hc,hi,a,ha,b,hb,ea,eb,es⟩ := (ok t ht).sound _ hm hy
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  obtain ⟨av,ai⟩ := member_group.mp ha
  obtain ⟨bv,bi⟩ := member_group.mp hb
  obtain ⟨cv,ci⟩ := member_group.mp hw
  obtain ⟨d₁,d₂,d₃⟩ := (paint_mem.mp ht).2.2
  change w.2=r.1 at hi
  change a.1+b.1= -w.1 at es
  unfold DistinctWitness
  rw [← hi,← ea,← eb]
  exact ⟨fun e => d₁ (ai.symm.trans ((congrArg _ e).trans bi)),
    fun e => d₂ (ai.symm.trans ((congrArg _ e).trans ci)),
    fun e => d₃ (bi.symm.trans ((congrArg _ e).trans ci)),
    a.1,b.1,w.1,av,bv,cv,by rw [es,neg_add_cancel]⟩

theorem full (ok : ∀ t ∈ paints h, Reports (split (label l) t) (f t))
    (cap : l.length ≤ 2^h) {i p} (hw : DistinctWitness l i p) :
    ∃ r ∈ gathered h f, r.1=i ∧ r.2.1=true := by
  obtain ⟨hne,hi,hj,a,b,c,ea,eb,ec,es⟩ := hw
  obtain ⟨ha,_⟩ := List.getElem?_eq_some_iff.mp ea
  obtain ⟨hb,_⟩ := List.getElem?_eq_some_iff.mp eb
  obtain ⟨hc,_⟩ := List.getElem?_eq_some_iff.mp ec
  obtain ⟨t,ht,ca,cb,cc⟩ := separating (ha.trans_le cap) (hb.trans_le cap)
    (hc.trans_le cap) hne hi hj
  have h₁ : (a,p.1) ∈ A (split (label l) t) := member_group.mpr ⟨ea,ca⟩
  have h₂ : (b,p.2) ∈ B (split (label l) t) := member_group.mpr ⟨eb,cb⟩
  have h₃ : (c,i) ∈ group t t.2.2.2 (label l) := member_group.mpr ⟨ec,cc⟩
  have h₄ : flip (c,i) ∈ C (split (label l) t) := List.mem_map_of_mem h₃
  obtain ⟨r,hr,hy⟩ := (ok t ht).full _ h₄
    ⟨p,_,h₁,_,h₂,rfl,rfl,show a+b= -c by linarith⟩
  exact ⟨r,List.mem_flatMap.mpr ⟨_,ht,hr⟩,hy⟩

theorem correct (ok : ∀ t ∈ paints h, Reports (split (label l) t) (f t))
    (cap : l.length ≤ 2^h) : DistinctCorrect l (answer l h f) := by
  have hb : ∀ r ∈ gathered h f, r.2.1=true → r.1 < 2^h := by
    intro r hr hy
    obtain ⟨_,_,_,_,_,_,_,_,e,_⟩ := sound ok hr hy
    obtain ⟨p,_⟩ := List.getElem?_eq_some_iff.mp e
    exact p.trans_le cap
  refine ⟨by simp [answer,answerList],?_⟩
  intro i hi
  refine ⟨answerAt h (gathered h f) i,?_,?_⟩
  · simp [answer,answerList,List.getElem?_map,List.getElem?_range hi]
  · rcases answer_cases h (gathered h f) hb (hi.trans_le cap) with
      ⟨r,hr,e,hy,eq⟩|⟨missed,none⟩
    · rw [eq,←e]
      exact Or.inl ⟨hy,sound ok hr hy⟩
    · refine Or.inr ⟨missed,?_⟩
      rintro ⟨p,hp⟩
      obtain ⟨r,hr,e,hy⟩ := full ok cap hp
      exact none _ hr e hy

end Colour
end RealT4
