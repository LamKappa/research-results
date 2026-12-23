module

public import OFT.Chunks
public import OFT.Grid

/-! The information present on the current operation. A cursor contains
only the completed prefix and the length that has been revealed next. -/
@[expose] public section

noncomputable section
namespace OFT

structure Cursor where
  pre : Gaps
  d : ℝ
deriving Inhabited

namespace Cursor
def seen (a : Cursor) := a.pre ++ [a.d]
def stop (a : Cursor) := a.seen.sum
def cls (a : Cursor) := grade a.seen
def Started (a : Cursor) (x : ℝ) := a.pre.sum < x ∨
  (a.pre ≠ [] ∧ grade a.pre = a.cls)

structure Fits (a : Cursor) (g : Gaps) (x : ℝ) : Prop where
  exposed : a.seen <+: g
  lo : a.pre.sum ≤ x
  hi : x < a.stop

variable {a b : Cursor} {g : Gaps} {x y : ℝ}

@[simp] theorem seen_ne (a : Cursor) : a.seen ≠ [] := by simp [seen]
@[simp] theorem stop_eq (a : Cursor) : a.stop = a.pre.sum + a.d := by simp [stop,seen]

theorem Fits.tail (h : a.Fits g x) : ∃ v, g = a.pre ++ (a.d::v) := by
  obtain ⟨v,e⟩ := h.exposed
  exact ⟨v,by rw [← e,seen,List.append_assoc];rfl⟩

theorem Fits.finish (p : Positive g) (h : a.Fits g x) : a.stop ≤ g.sum :=
  p.sum_le h.exposed

theorem exists_fit (p : Positive g) (hx : 0 ≤ x) (hu : x < g.sum) :
    ∃ a, Fits a g x := by
  induction g generalizing x with
  | nil => simp at hu;linarith
  | cons d g ih =>
    rw [List.sum_cons] at hu
    by_cases h : x < d
    · exact ⟨⟨[],d⟩,List.prefix_append [d] g,by simp [hx],by simpa using h⟩
    obtain ⟨a,ha⟩ := ih (Positive.cons_iff.mp p).2 (x:=x-d) (by linarith) (by linarith)
    refine ⟨⟨d::a.pre,a.d⟩,?_,?_,?_⟩
    · obtain ⟨v,e⟩ := ha.exposed
      exact ⟨v,by simp [seen] at e ⊢;exact e⟩
    · simp only [List.sum_cons];linarith [ha.lo]
    · have hh := ha.hi
      simp only [stop_eq,List.sum_cons] at hh ⊢
      linarith

theorem Fits.unique (p : Positive g) (ha : a.Fits g x) (hb : b.Fits g x) : a = b := by
  obtain ⟨u,hu⟩ := ha.tail
  obtain ⟨v,hv⟩ := hb.tail
  have hh : ∀ (a b : Cursor) (u v : Gaps), a.Fits g x → b.Fits g x →
      g = a.pre ++ a.d::u → g = b.pre ++ b.d::v →
      ∀ w : Gaps, b.pre = a.pre ++ w → a.d::u = w ++ b.d::v → a = b := by
    rintro a b u v h h' _ _ (_|⟨z,w⟩) hw he
    · simp only [List.append_nil] at hw
      have hd := (List.cons.inj he).1
      cases a; cases b; congr; exact hw.symm
    · simp only [List.cons_append,List.cons.injEq] at he
      have e : a.seen <+: b.pre :=
        ⟨w,by rw [seen,List.append_assoc,hw,he.1];rfl⟩
      have pb : Positive b.pre := (p.prefix h'.exposed).of_append
      exact False.elim (h.hi.not_ge ((pb.sum_le e).trans h'.lo))
  rcases List.append_eq_append_iff.mp (hu.symm.trans hv) with ⟨w,h,e⟩|⟨w,h,e⟩
  · exact hh a b u v ha hb hu hv w h e
  · exact (hh b a v u hb ha hv hu w h e).symm

def current (g : Gaps) (x : ℝ) : Cursor := by
  classical
  exact if h : ∃ a, Fits a g x then h.choose else default

theorem Fits.current_eq (p : Positive g) (ha : a.Fits g x) : current g x = a := by
  have h : ∃ b, Fits b g x := ⟨_,ha⟩
  simp only [current,dite_eq_left h]
  exact h.choose_spec.unique p ha

theorem current_fits (p : Positive g) (hx : 0 ≤ x) (hu : x < g.sum) :
    Fits (current g x) g x := by
  obtain ⟨a,h⟩ := exists_fit p hx hu
  rwa [h.current_eq p]

theorem Fits.step (p : Positive g) (ha : a.Fits g x)
    (h : x ≤ y) (hu : y ≤ a.stop) (hb : b.Fits g y) :
    b = a ∨ b.pre = a.seen ∧ y = a.stop := by
  rcases hu.eq_or_lt with he|he
  · right
    obtain ⟨v,ev⟩ := ha.exposed
    cases v with
    | nil =>
      simp only [List.append_nil] at ev
      exact False.elim ((hb.hi.trans_le (hb.finish p)).ne (show y = g.sum by rw [he,←ev];rfl))
    | cons d v =>
      have hd : 0 < d := p d (by rw [← ev];simp)
      have e : Fits ⟨a.seen,d⟩ g y := by
        refine ⟨⟨v,?_⟩,he.ge,?_⟩
        · rw [←ev,seen,List.append_assoc];rfl
        · rw [he,stop_eq ⟨a.seen,d⟩]; exact lt_add_of_pos_right _ hd
      exact ⟨by rw [hb.unique p e],he⟩
  · exact Or.inl (hb.unique p ⟨ha.exposed,ha.lo.trans h,he⟩)

theorem Fits.interior (ha : a.Fits g x) (h : x ≤ y) (hu : y < a.stop) :
    a.Fits g y := ⟨ha.exposed,ha.lo.trans h,hu⟩

theorem Fits.fresh (p : Positive g) (h : a.Fits g x) (he : ¬ a.Started x) :
    x = a.pre.sum ∧ dy a.cls ≤ a.d := by
  have hx := le_antisymm (le_of_not_gt (fun h' => he (Or.inl h'))) h.lo
  refine ⟨hx,?_⟩
  have hp := p.prefix h.exposed
  have hd := grade_floor hp a.seen_ne
  have hpre : MaxGap a.pre < dy a.cls := by
    by_cases hn : a.pre = []
    · rw [hn,maxGap_nil]; exact dy_pos _
    have ht : grade a.pre < a.cls := lt_of_le_of_ne
      (grade_mono hp.of_append hn (List.prefix_append _ _)) (fun e => he (Or.inr ⟨hn,e⟩))
    exact (grade_ceil _).trans_le (dy_mono (by omega))
  by_contra! hn
  have hh : MaxGap a.seen ≤ max (MaxGap a.pre) a.d := by
    refine maxGap_le ((maxGap_nonneg _).trans (le_max_left ..)) ?_
    intro z hz
    rcases List.mem_append.mp hz with h'|h'
    · exact (le_maxGap h').trans (le_max_left ..)
    · rw [List.mem_singleton.mp h']; exact le_max_right ..
  exact (max_lt hpre hn).not_ge (hd.trans hh)

theorem Fits.after (p : Positive g) (ha : a.Fits g x) (h : x < y)
    (hu : y ≤ a.stop) (hb : b.Fits g y) :
    a.cls ≤ b.cls ∧ (b.Started y ↔ a.cls = b.cls) := by
  rcases ha.step p h.le hu hb with rfl|⟨he,hx⟩
  · exact ⟨le_rfl,iff_of_true (Or.inl (ha.lo.trans_lt h)) rfl⟩
  have e : a.seen <+: b.seen := by rw [←he];exact List.prefix_append _ _
  refine ⟨grade_mono (p.prefix ha.exposed) a.seen_ne e,?_⟩
  rw [Started,he,hx,stop]
  simp [cls]

end Cursor
end OFT
