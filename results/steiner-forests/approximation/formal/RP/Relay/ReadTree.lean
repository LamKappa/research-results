import RP.Relay.GrowthSegment
namespace Relay
open Reply

def Ticket.interpolate (u : Ticket) (l e : ℚ) :=
  let a := (e-l)/(u.right-l)
  between a u.leftWitness u.rightWitness

theorem Ticket.paid {b : Box} {u : Ticket} {l e : ℚ}
    (hb : b.legal) (hu : u.check b l) (hl : l ≤ e) (hr : e ≤ u.right) :
    b.test u.method u.useQ e (u.interpolate l e) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hu
  let t := (e-l)/(u.right-l)
  have ht : Unit t ∧ mix t l u.right=e := by
    rcases (hl.trans hr).eq_or_lt with he|he
    · have hy : e = l := le_antisymm (hr.trans he.ge) hl
      subst e
      simp [mix,t]
      exact ⟨le_rfl,zero_le_one⟩
    have hh := sub_pos.mpr he
    refine ⟨⟨div_nonneg (sub_nonneg.mpr hl) hh.le,
      (div_le_one hh).mpr (by linarith only [hr])⟩,?_⟩
    unfold mix t
    field_simp
    ring
  have h := Box.test_mix hb ht.1 hu.1.2 hu.2
  rw [ht.2] at h
  exact h

def defaultReply : Reply := ⟨0,0,0⟩
def seek (e : ℚ) : ℚ → List Ticket → Method × Reply
 | _, [] => (.basic,defaultReply)
 | a, u::us => if e ≤ u.right then (u.method,u.interpolate a e) else seek e u.right us

theorem seek_ok {w : Box} {l e : ℚ} {t : List Ticket}
    (hw : w.legal) (ht : series w l t) (hn : t = [] → l < e) (hl : l ≤ e) (hu : e ≤ w.endE) :
    ∃ b, w.test (seek e l t).1 b e (seek e l t).2 := by
  induction t generalizing l with
  | nil =>
    simp only [series,decide_eq_true_eq] at ht
    exact ((not_lt_of_ge (hu.trans ht)) (hn rfl)).elim
  | cons i is ih =>
    simp only [series,Bool.and_eq_true] at ht
    rw [seek]
    split
    · next he =>
      have hx := Ticket.paid (u:=i) (b:=w) (l:=l) (e:=e) hw ht.1 hl he
      dsimp only
      exact ⟨i.useQ,hx⟩
    · next he => exact ih (l:=i.right) ht.2 (fun _ => lt_of_not_ge he) (le_of_not_ge he)

def Tree.loaded : Tree → Bool
 | .leaf ks => !ks.isEmpty
 | .price _ l r | .level _ l r => l.loaded && r.loaded

def Tree.lookup (s x e : ℚ) : Tree → Method × Reply
 | .leaf ks => seek e 0 ks
 | .price a l r => if s ≤ a then lookup s x e l else lookup s x e r
 | .level a l r => if x ≤ a then lookup s x e l else lookup s x e r

theorem pointSub {w : Box} {s x : ℚ} (h : w.contains s x) (hw : w.legal)
    (hf : w.pr = decide (1 < x)) : (point s x).Sub w := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine ⟨hw,?_,hf.symm,h1,h2,h3,h4⟩
  refine ⟨hw.1.trans h1,le_rfl,h2.trans hw.2.2.1, hw.2.2.2.1.trans h3, le_rfl,
    h4.trans hw.2.2.2.2.2.1,?_⟩
  simp only [point,decide_eq_true_eq]
  split
  · exact le_of_lt (by assumption)
  · exact le_of_not_gt (by assumption)

theorem Tree.found {s x e : ℚ} {w : Box} {t : Tree}
    (ht : t.verify w) (hh : t.loaded) (hc : w.contains s x) (hf : w.pr = decide (1<x))
    (he : 0 ≤ e) (hJ : e ≤ J) (hu : e ≤ p*expiry x) :
    let r := t.lookup s x e
    answers s x e (if w.pr then r.1 else Method.basic) r.2 := by
  induction t generalizing w with
  | leaf ks =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ht
    have h1 := pointSub hc ht.1 hf
    have ht1 : ks = [] → 0 < e := by
      intro hk
      subst ks; cases hh
    have hE : e ≤ w.endE := by
      unfold Box.endE
      split
      · exact hJ
      · next h =>
        have hc0 := lt_of_le_of_ne ht.1.2.2.2.1 (Ne.symm h)
        exact le_min hJ (hu.trans (mul_le_mul_of_nonneg_left (expiry_dec hc0 hc.2.2.1) ppos.le))
    have ho := seek_ok ht.1 ht.2 ht1 he hE
    rw [lookup]
    cases hk : seek e 0 ks with
    | mk m q =>
      rw [hk] at ho
      obtain ⟨b,hb⟩ := ho
      cases hw : w.pr with
      | true =>
        exact h1.reduce hb (fun hz => by simp [hw] at hz) rfl
      | false =>
        have he' : w.test .basic b e q := by
          simp only [Box.test,Bool.and_eq_true] at hb ⊢
          exact ⟨⟨hb.1.1,by simp [Box.extra,hw]⟩,hb.2⟩
        exact h1.reduce he' (fun _ => rfl) rfl
  | price a l r il ir =>
    change (l.verify (w.left a) && r.verify (w.right a))=true at ht
    change (l.loaded && r.loaded)=true at hh
    rw [Bool.and_eq_true] at hh ht
    rw [lookup]
    split
    · next h => exact il (w:=w.left a) ht.1 hh.1 ⟨hc.1,h,hc.2.2⟩ hf
    · next h => exact ir (w:=w.right a) ht.2 hh.2 ⟨le_of_not_ge h,hc.2⟩ hf
  | level a l r il ir =>
    change (l.verify (w.bot a) && r.verify (w.top a))=true at ht
    change (l.loaded && r.loaded)=true at hh
    rw [Bool.and_eq_true] at hh ht
    rw [lookup]
    split
    · next h => exact il (w:=w.bot a) ht.1 hh.1 ⟨hc.1,hc.2.1,hc.2.2.1,h⟩ hf
    · next h => exact ir (w:=w.top a) ht.2 hh.2 ⟨hc.1,hc.2.1,le_of_not_ge h,hc.2.2.2⟩ hf

end Relay

