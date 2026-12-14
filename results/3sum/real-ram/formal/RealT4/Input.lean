import RealT4.GatherHits

/-! Ordinary input and output types. No certificates, labels or preprocessing
are input. A false answer is represented by (false,0,0). Positions are zero based. -/
namespace RealT4

abbrev Triple := List ℝ × List ℝ × List ℝ
def Within (n : ℕ) (x : Triple) :=
  x.1.length ≤ n ∧ x.2.1.length ≤ n ∧ x.2.2.length ≤ n

def Witness (x : Triple) (c : ℝ) (p : Board.Pt) :=
  ∃ a b, x.1[p.1]?=some a ∧ x.2.1[p.2]?=some b ∧ a+b=c

def AnswerFor (x : Triple) (c : ℝ) (r : Board.Answer) :=
  (r.1=true ∧ Witness x c r.2) ∨ (r=Board.miss ∧ ¬∃ p, Witness x c p)

def Correct (x : Triple) (out : List Board.Answer) :=
  out.length=x.2.2.length ∧ ∀ j, ∀ hj : j < x.2.2.length,
    ∃ r, out[j]?=some r ∧ AnswerFor x x.2.2[j] r

namespace Board
open RealT4.Ordered

def label (l : List ℝ) : Block := l.zip (List.range l.length)
def tagged (x : Triple) : Instance := (label x.1,label x.2.1,label x.2.2)

@[simp] theorem label_length (l : List ℝ) : (label l).length=l.length := by
  simp [label]

theorem label_get {l : List ℝ} {i : ℕ} (h : i < l.length) :
    (label l)[i]'(by simpa using h) = (l[i],i) := by
  simp [label,List.getElem_zip]

theorem label_mem {l : List ℝ} {a : Item} : a ∈ label l ↔ l[a.2]?=some a.1 := by
  rw [List.mem_iff_getElem,List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨i,h,rfl⟩
    have hi : i < l.length := by simpa using h
    rw [label_get hi]
    exact ⟨hi,rfl⟩
  · rintro ⟨h,he⟩
    exact ⟨a.2,by simpa using h,by rw [label_get h,he]⟩

variable {n : ℕ} {x : Triple}

theorem fit_label {l : List ℝ} (h : l.length ≤ n) : fits n (label l) := by
  refine ⟨by simpa using h,?_⟩
  intro a ha
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp (label_mem.mp ha)
  exact hi.trans_le h

theorem tagged_fits (h : Within n x) : Fits n (tagged x) :=
  ⟨fit_label h.1,fit_label h.2.1,fit_label h.2.2⟩

theorem unique_tags (x : Triple) : authentic (tagged x) := by
  intro a ha b hb he
  have h₁ : x.2.2[a.2]?=some a.1 := label_mem.mp ha
  have h₂ : x.2.2[b.2]?=some b.1 := label_mem.mp hb
  rw [he,h₂] at h₁
  exact Prod.ext (Option.some.inj h₁).symm he

theorem found_iff (x : Triple) (c : ℝ) (p : Pt) :
    found (tagged x) c p ↔ Witness x c p := by
  constructor
  · rintro ⟨a,ha,b,hb,hi,hj,e⟩
    have ia : x.1[a.2]?=some a.1 := label_mem.mp ha
    have ib : x.2.1[b.2]?=some b.1 := label_mem.mp hb
    exact ⟨a.1,b.1,hi ▸ ia,hj ▸ ib,e⟩
  · rintro ⟨a,b,ha,hb,e⟩
    exact ⟨(a,p.1),label_mem.mpr ha,(b,p.2),label_mem.mpr hb,rfl,rfl,e⟩

theorem to_original {out : List Answer} (h : GoodList (tagged x) out) : Correct x out := by
  obtain ⟨f,rfl,hf⟩ := h
  change Correct x ((label x.2.2).map f)
  refine ⟨by simp,?_⟩
  intro i hi
  have he := label_get hi
  have im : (x.2.2[i],i) ∈ label x.2.2 := label_mem.mpr (List.getElem?_eq_getElem hi)
  refine ⟨f (x.2.2[i],i),?_,?_⟩
  · rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa using hi),he];rfl
  · have hv := hf _ im
    simp only [reply,possible,found_iff] at hv
    exact hv

theorem result_correct {h : ℕ} {rs : List Report} (f : Reports (tagged x) rs)
    (hc : x.2.2.length < 2^h) :
    Correct x (answerList h rs (List.range x.2.2.length)) := by
  have hv : ∀ t ∈ C (tagged x), t.2<2^h := (fit_label hc.le).2
  have he := answer_spec f (unique_tags x) hv
  have heq : (C (tagged x)).map Prod.snd = List.range x.2.2.length :=
    List.map_snd_zip (by simp)
  rw [heq] at he
  exact to_original he

end Board

noncomputable section
namespace Circuit
open RealT4.Board RealT4.Machine
variable {I X : Type} [Fmt X] {C : Context I X}

def Eval.label {l : I → List ℝ} (f : Eval C l) (s : Budget C (fun i => (l i).length))
    (w : Short C C.vol) : Eval C (fun i => Board.label (l i)) :=
  f.zip ((f.len s w).range s) (C.const 0) s (by simp)

def Eval.tagged {x : I → Triple} (f : Eval C x) (w : Short C C.vol)
    (a : Budget C (fun i => (x i).1.length))
    (b : Budget C (fun i => (x i).2.1.length)) (c : Budget C (fun i => (x i).2.2.length)) :
    Eval C (fun i => Board.tagged (x i)) :=
  (f.left.label a w).both ((f.right.left.label b w).both (f.right.right.label c w))

end Circuit
end
end RealT4
