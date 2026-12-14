import ST.FanPrice
namespace ST
open KSum Local
/-! Menus used solely for the existence argument. A missing fork
requires no physical transaction. -/
inductive Mark where
  | ordinary | star | discount (i j : ℕ)
  deriving DecidableEq, Repr

def Mark.good (k : ℕ) : Mark → Prop
  | .ordinary | .star => True
  | .discount i j => k=1 ∧ i<4 ∧ j<4

def Mark.classify (k t : ℕ) : Mark :=
  if t = 0 then .ordinary else if t = 1 then .star else
  if k=1 then .discount ((t-2)/4) ((t-2)%4) else .ordinary

noncomputable section
def Fan.bill (w : Fan) (k : ℕ) : Mark → ℝ
  | .ordinary => w.reg k
  | .star => w.star k
  | .discount i j => w.reg k - w.discount i j

def choices : Finset (ℕ × ℕ) := (Finset.range 8) ×ˢ Finset.range 18

theorem contains {i j} (hi : i<8) (hj : j<18) : (i,j) ∈ choices :=
  Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,Finset.mem_range.mpr hj⟩

theorem avail : choices.Nonempty := ⟨(0,0),contains (by decide) (by decide)⟩

def Fan.evaluate (w : Fan) (k : ℕ) (x : ℕ × ℕ) :=
  (w.orient x.1).bill k (Mark.classify k x.2)

def Fan.best (w : Fan) (k : ℕ) :=
  (choices.image (w.evaluate k)).min' (avail.image _)

def Fan.win (w : Fan) (k : ℕ) := w.reg k - w.best k

theorem Fan.attain (w : Fan) (k : ℕ) :
    ∃ i<8, ∃ t, Mark.good k t ∧ (w.orient i).bill k t = w.best k := by
  obtain ⟨⟨i,j⟩,h,r⟩ := Finset.mem_image.mp (Finset.min'_mem (choices.image (w.evaluate k))
    (avail.image _))
  simp only [choices,Finset.mem_product,Finset.mem_range] at h
  refine ⟨i,h.1,Mark.classify k j,?_,r⟩
  unfold Mark.classify
  split_ifs <;> simp only [Mark.good]
  exact ⟨by assumption,by omega,by omega⟩

theorem Fan.le_price (w : Fan) (k i j : ℕ) (hi : i < 8) (hj : j < 18) :
    w.best k ≤ (w.orient i).bill k (Mark.classify k j) :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(i,j),contains hi hj,rfl⟩)

theorem Fan.static {w : Fan} (h : w.Good) (k i) (hi : i < 12) :
    value w.rows (offer k i) ≤ w.avg k - w.best k := by
  by_cases e : i < 8
  · rw [offer_reg h _ _ e]
    exact sub_le_sub_left (w.le_price k i 0 e (by decide)) _
  rw [offer_star h _ _ (by omega) hi]
  exact sub_le_sub_left (w.le_price k (2*(i-8)) 1 (by omega) (by decide)) _

theorem Fan.dynamic {w : Fan} (h : w.Good) (i) (hi : i<8) (u) (hu : u<4) (v) (hv : v<4) :
    value w.rows (offer 1 i) + Deal.f (3+u+v) (quote w.rows i u v) ≤ w.avg 1 - w.best 1 := by
  rw [offer_reg h _ _ hi,←report_eq h i u v hi]
  have e := w.le_price 1 i (2+4*u+v) hi (by omega)
  rw [Mark.classify,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl,
    show (2+4*u+v-2)/4=u by omega,show (2+4*u+v-2)%4=v by omega,bill,Fan.discount] at e
  linarith

theorem Fan.primary (w : Fan) (k : ℕ) :
    value w.rows (offer k 0) = w.avg k - w.reg k := value_sub _ (band k) (original k 0)

theorem Fan.certified {w : Fan} (h : w.Good) :
    value w.rows rebateForm ≤
      rates.r*(w.win 1 + value w.rows (offer 1 0)) +
      rates.t*(w.win 3 + value w.rows (offer 3 0)) := by
  have t := obs_bound _ (Fan.sane h) (Fan.static h 1) (Fan.static h 3) (Fan.dynamic h)
  rw [w.primary,w.primary,Fan.win,Fan.win]
  linarith

theorem premium_le (k n) : premium k n ≤ premium (k+1) n :=
  sub_le_sub_right (H_mono (by omega : n+2+k ≤ n+2+(k+1))) _

theorem run_mono {l : List ℝ} (hl : ∀ a∈l,0≤a) {p q : ℕ → ℝ}
    (h : ∀ i, p i ≤ q i) : run l p ≤ run l q := by
  induction l generalizing p q with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [run,run]
    exact add_le_add (mul_le_mul_of_nonneg_right (h 0) (hl a List.mem_cons_self))
      (ih (fun _ hn => hl _ (List.mem_cons_of_mem _ hn)) (fun i => h (i+1)))

theorem Fan.empty_off {w : Fan} (ok : w.Good) (z : w.right.on = []) (k) :
    w.reg k ≤ w.star k := by
  rw [reg_price,star_price,z,run,add_zero]
  apply le_add_of_le_of_nonneg _ (div_nonneg ok.2.1 (by norm_num))
  exact add_le_add (mul_le_mul_of_nonneg_right
    (sub_le_sub_right (H_mono (by omega : k+1≤k+2)) _) ok.1.1)
      (run_mono ok.1.2.1 (premium_le k))
end
end ST
