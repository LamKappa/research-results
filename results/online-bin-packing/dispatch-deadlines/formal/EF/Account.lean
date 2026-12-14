import OBP.Seed
import EF.Buffer

/-! The potential discounts unspent stock by its final packing cost. -/
noncomputable section
namespace OBP.EF.Batch
open Multiset

structure Account (A : Online) (q H t : ℝ) where
  xs : List Item
  K : ℕ
  B : ℕ
  R : ℕ
  done : Bin
  kept : Bin
  dust : Bin
  ready : Ready A xs K t
  split : (xs : Bin) = done + kept + dust
  sent : Pack B done
  later : Late t H q R kept
  fuel : Stock t H q dust

namespace Account
variable {A : Online} {q H t : ℝ}

def start (A : Online) (q H : ℝ) : Account A q H 0 where
  xs := []
  K := 0
  B := 0
  R := 0
  done := 0
  kept := 0
  dust := 0
  ready := Ready.nil A 0
  split := by simp
  sent := .nil
  later := .nil
  fuel := by simp [Stock,Spans]

def score (w : Account A q H t) :=
  (7*(w.K:ℝ) - 16*w.B - 9*w.R)*(1-q) - 9*vol w.dust

@[simp] theorem score_start (A q H) : (start A q H).score = 0 := by simp [score,start]

theorem batch {l : List Bag} {E W : Bag} {P : Pref} (w : Account A q H t)
    (act : Obeys A (select P)) (plain : Plain P l) (lab : Label l E W)
    (ht : 0 ≤ t) (hh : t < H) (hq : 0 < q)
    (he : E.sum ≤ 1) (he' : 0 ≤ E.sum) (hw : ∀ y ∈ W, 0 < y ∧ y ≤ 1-q)
    (hen : W.card + (1:ℝ) ≤ vol w.dust) :
    ∃ z : Account A q H (t+1), z.K = w.K+l.length ∧ z.R = w.R+W.card ∧
      vol w.dust - (W.card+1:ℝ) ≤ vol z.dust ∧
      w.score + (7*(l.length:ℝ)-7-9*(E.sum+W.sum))
        - (7*(l.length:ℝ)-7+9*W.card)*q ≤ z.score := by
  obtain ⟨ys,g,eq⟩ := play act ht hh w.ready plain lab
  obtain ⟨a,b,es,gb,fit,lo,hi⟩ := fillEarly w.fuel hq hh.le he he'
    (by linarith [Nat.cast_nonneg (α:=ℝ) W.card])
  rw [es,vol_add] at hen
  obtain ⟨c,d,ec,gd,late,hlo,hhi⟩ := fillLate gb hq hw (by linarith)
  let z : Account A q H (t+1) := {
    xs := ys, K := w.K+l.length, B := w.B+1, R := w.R+W.card
    done := stamped t t E+a+w.done
    kept := w.kept+(stamped t H W+c)
    dust := d
    ready := g
    split := by rw [eq,w.split,es,ec]; abel
    sent := Pack.add fit w.sent
    later := (w.later.join late).later (by linarith)
    fuel := gd.later (by linarith) }
  refine ⟨z,rfl,rfl,?_,?_⟩
  · change _ ≤ vol d
    rw [es,ec,vol_add,vol_add]; linarith
  simp only [score,z,Nat.cast_add,Nat.cast_one,es,ec,vol_add]
  linarith only [lo,hlo]

private theorem split_points_card (p : Bin) (n r : ℕ) (h : p.card = n+r) :
    ∃ a b : Bin, p = a+b ∧ a.card=n ∧ b.card=r := by
  induction n generalizing p with
  | zero => exact ⟨0,p,by simp,by simp,by simpa using h⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := card_pos_iff_exists_mem.mp (show 0 < p.card by omega)
    obtain ⟨s,rfl⟩ := exists_cons_of_mem hx
    rw [card_cons] at h
    obtain ⟨a,b,rfl,ha,hb⟩ := ih s (by omega)
    exact ⟨x ::ₘ a,b,by rw [cons_add],by simp [ha],hb⟩

theorem finish {N : ℕ} (w : Account A q H t) (ht : 0 ≤ t) (hh : t < H)
    (hq : 0 < q) (hu : q ≤ 1/39) (hn : 1/3=(N:ℝ)*q) (en : 1 ≤ vol w.dust)
    (C : ℝ) (hc : 9 + 7*C*(1-q) ≤ w.score) :
    ∃ ys, Valid ys ∧ vol w.dust ≤ (opt ys:ℝ) ∧
      (opt ys:ℝ) ≤ 3*w.K + (w.R:ℝ) + 1 ∧ 16/7 * (opt ys:ℝ) + C < cost A ys := by
  have gap : Gap A w.xs t H := by
    refine ⟨w.ready.1,ht,hh,w.ready.2.1,?_⟩
    intro b hb
    obtain ⟨y,hy,hd⟩ := w.ready.2.2.1 b hb
    exact ⟨y,hy,hd.le⟩
  obtain ⟨r,hc',hr⟩ := stock_pack (l:=t) (u:=H) (m:=0) hq hn (by linarith)
    w.fuel.2 (by simp) (by simpa) (by rw [add_zero]; exact w.fuel.1)
  rw [add_zero] at hc'
  obtain ⟨ys,p,hv,ey,ec,cp,hp⟩ := gap.points hq (by linarith) (w.R+r)
  obtain ⟨a,b,ep,ha,hb⟩ := split_points_card p w.R r cp
  rw [ep] at hp
  have pra := w.later.use a ha (fun x hx => hp x (mem_add.mpr (.inl hx)))
  have prb := hr b hb (fun x hx => hp x (mem_add.mpr (.inr hx)))
  rw [add_zero] at prb
  have pack : Pack (w.B + w.R + r) (ys : Bin) := by
    rw [ey,w.split,ep,show w.done+w.kept+w.dust+(a+b) =
      w.done+(w.kept+a)+(w.dust+b) by abel]
    exact (w.sent.combine pra).combine prb
  have ub : (opt ys:ℝ) ≤ w.B + (w.R:ℝ) + r := by exact_mod_cast opt_le pack
  have inside : w.dust ≤ (ys : Bin) := by
    rw [ey,w.split]
    exact (le_add_left w.dust (w.done+w.kept)).trans (le_add_right _ _)
  have hvol := FF.volume_le (FF.positive_input hv) inside
  refine ⟨ys,hv,hvol.trans (opt_pack hv).volume,?_,?_⟩
  · have vv := FF.volume_le (FF.positive_input w.ready.1)
      (show w.dust ≤ (w.xs : Bin) by rw [w.split]; exact le_add_left _ _)
    have cap := (A.packing w.ready.1).volume
    have lim : opt ys ≤ cost A ys := opt_le (A.packing hv)
    rw [ec,cost,w.ready.2.2.2] at lim
    rw [cost,w.ready.2.2.2] at cap
    have uu : (opt ys:ℝ) ≤ (w.K:ℝ)+(w.R+r:ℝ) := by exact_mod_cast lim
    have le1 := mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ 1-q by linarith)
      (show 0 ≤ (w.K:ℝ) by positivity)
    have rr : (r:ℝ) ≤ 2*(w.K:ℝ)+1 := by
      apply le_of_mul_le_mul_right _ (show 0 < 1-q by linarith)
      linarith only [le1,hc',vv,cap]
    linarith
  rw [ec,cost,w.ready.2.2.2]
  push_cast
  unfold score at hc
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1-q by linarith)
  linarith only [hc,hc',hq,mul_le_mul_of_nonneg_right ub (show 0 ≤ 1-q by linarith)]

end Account
end OBP.EF.Batch
