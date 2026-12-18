import RP.Receipt.BlendMixed
namespace Rates
open Relay (Unit mix)
open Window

def Segment.pick (t : Segment) (l x : ℚ) :=
  let a := (x-l)/(t.right-l)
  blend a t.lo t.hi

theorem Segment.correct {w : Window} {t : Segment} {l x : ℚ}
    (h : t.ok w l) (hl : l ≤ x) (hr : x ≤ t.right) :
    w.applies x (t.pick l x) t.rule := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  let a := (x-l)/(t.right-l)
  have ha : Unit a ∧ mix a l t.right=x := by
    rcases (hl.trans hr).eq_or_lt with he|he
    · have hy : x=l := le_antisymm (hr.trans he.ge) hl
      subst x
      simp [mix,a]
      exact ⟨le_rfl,zero_le_one⟩
    have hp := sub_pos.mpr he
    refine ⟨⟨div_nonneg (sub_nonneg.mpr hl) hp.le,
      (div_le_one hp).mpr (by linarith only [hr])⟩,?_⟩
    unfold mix a
    field_simp
    ring
  have ht := blend_applies ha.1 h.1.2 h.2
  rw [ha.2] at ht
  exact ht

abbrev Grant := Option Plan × Response
def seek (x : ℚ) : ℚ → List Segment → Grant
  | _,[] => (none,⟨0,0,0⟩)
  | a,t::l => if x ≤ t.right then (t.rule,t.pick a x) else seek x t.right l

theorem seek_ok {w : Window} {l : List Segment} {a x : ℚ}
    (ht : series w a l) (hn : l = [] → a < x) (hl : a ≤ x) (hr : x ≤ 1) :
    w.applies x (seek x a l).2 (seek x a l).1 := by
  induction l generalizing a with
  | nil =>
    simp only [series,decide_eq_true_eq] at ht
    exact ((not_lt_of_ge (hr.trans ht)) (hn rfl)).elim
  | cons t l ih =>
    simp only [series,Bool.and_eq_true] at ht
    rw [seek]
    split
    next he => exact Segment.correct ht.1 hl he
    next he => exact ih ht.2 (fun _ => lt_of_not_ge he) (le_of_not_ge he)

def Tree.lookup (s f x : ℚ) : Tree → Grant
  | .leaf l => seek x 0 l
  | .price a l r => if s ≤ a then lookup s f x l else lookup s f x r
  | .level a l r => if f ≤ a then lookup s f x l else lookup s f x r

theorem Tree.found {w : Window} {t : Tree} {s f x : ℚ} (ht : t.verify w)
    (hb : w.inBox s f) (hx : Unit x) (hf : Unit f) :
    (w.atPoint s f).applies x (t.lookup s f x).2 (t.lookup s f x).1 := by
  induction t generalizing w with
  | leaf l =>
    change series w 0 l=true at ht
    have hn : l=[] → (0:ℚ)<x := by
      intro h
      subst l
      norm_num [series] at ht
    exact hb.applies hx hf (seek_ok ht hn hx.nn hx.le)
  | price a l r il ir =>
    change (l.verify (w.left a) && r.verify (w.right a))=true at ht
    rw [Bool.and_eq_true] at ht
    rw [lookup]
    split
    next h => exact il (w:=w.left a) ht.1 ⟨hb.1,h,hb.2.2⟩
    next h => exact ir (w:=w.right a) ht.2 ⟨le_of_not_ge h,hb.2⟩
  | level a l r il ir =>
    change (l.verify (w.bot a) && r.verify (w.top a))=true at ht
    rw [Bool.and_eq_true] at ht
    rw [lookup]
    split
    next h => exact il (w:=w.bot a) ht.1 ⟨hb.1,hb.2.1,hb.2.2.1,h⟩
    next h => exact ir (w:=w.top a) ht.2 ⟨hb.1,hb.2.1,le_of_not_ge h,hb.2.2.2⟩

end Rates
