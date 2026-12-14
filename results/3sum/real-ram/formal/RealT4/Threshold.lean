import RealT4.Dispersion

noncomputable section
namespace RealT4.Det
open RealT4.Board RealT4.Ordered RealT4.Circuit

def failed (g : Grid) (a : Axis) (r : Window) (p : ℕ) (t : ℝ) :=
  decide (128*t ≤ width g r ∧ 65536*closePairs g a r t < p*p)
def scaleTest (g : Grid) (a b : Axis) (r : Window) (p j : ℕ) :=
  if j=0 then true else failed g a r p (readReal b (j-1))
def level (g : Grid) (a b : Axis) (r : Window) (p : ℕ) :=
  Search.seek b.1 b.2.1 (scaleTest g a b r p)
def threshold (g : Grid) (a b : Axis) (r : Window) :=
  readReal b (level g a b r (count g r))

structure Selected (g : Grid) (a : Axis) (r : Window) (t : ℝ) : Prop where
  positive : 0 < count g r
  scale_nonneg : 0 ≤ t
  fits : 128*t ≤ width g r
  sparse : Sparse g a r t
  dense : count g r * count g r ≤ 65536*closePairs g a r t

variable {g : Grid} {a b : Axis} {r : Window} {j : ℕ} {t : ℝ}

theorem length_pos (hb : Book (arms g a) b) : 0 < b.2.1 := by
  obtain ⟨k,hk,_⟩ := hb.covers (zero_arm _ _)
  omega

theorem top_dense (v : OK g a r) (hb : Book (arms g a) b) :
    closePairs g a r (readReal b (b.2.1-1))=count g r * count g r := by
  apply dense_all
  intro x hx y hy
  obtain ⟨i,hi,e⟩ := hb.covers (v.geom.law (within hx) (within hy)).2.2.2
  exact e.symm.trans_le (hb.asc hi (by omega) (by omega))

theorem trn (v : OK g a r) (hb : Book (arms g a) b) :
    let p := count g r
    let i := level g a b r p
    i < b.2.1 ∧ scaleTest g a b r p i=true ∧ failed g a r p (readReal b i)=false := by
  let p := count g r
  have ht : scaleTest g a b r p b.2.1=false := by
    rw [scaleTest,ite_eq_right (length_pos hb).ne',failed,top_dense v hb]
    exact decide_eq_false (fun z => by
      have hh : 65536*(p*p)<p*p := z.2
      omega)
  have he := Search.transition (scaleTest g a b r p) hb.len (by simp [scaleTest]) ht
  dsimp only at he ⊢
  exact ⟨he.1,he.2.1,by simpa [scaleTest,level,p] using he.2.2⟩

theorem prev_sparse (v : OK g a r) (hb : Book (arms g a) b)
    (hp : 0 < count g r) (hj : j < b.2.1)
    (hprev : scaleTest g a b r (count g r) j=true) :
    Sparse g a r (readReal b j) := by
  have prev : ∀ x ∈ members g r, ∀ y ∈ members g r,
      dist g a r.1 x y < readReal b j →
      ∃ i < j, readReal b i = dist g a r.1 x y := by
    intro x hx y hy he
    obtain ⟨k,hk,h⟩ := hb.covers (v.geom.law (within hx) (within hy)).2.2.2
    refine ⟨k,?_,h⟩
    by_contra hn
    exact (not_lt.mpr (hb.asc hj hk (le_of_not_gt hn))) (h.trans_lt he)
  unfold Sparse
  by_cases z : j=0
  · have he : strictPairs g a r (readReal b j)=0 := by
      apply total_zero
      intro x hx
      apply List.countP_eq_zero.mpr
      intro y hy h
      obtain ⟨i,hi,_⟩ := prev x hx y hy (of_decide_eq_true h)
      omega
    rw [he,Nat.mul_zero]; exact Nat.mul_pos hp hp
  · rw [scaleTest,ite_eq_right z,failed] at hprev
    have he := (of_decide_eq_true hprev).2
    have hsub : strictPairs g a r (readReal b j) ≤ closePairs g a r (readReal b (j-1)) := by
      apply strict_below
      intro x hx y hy h
      obtain ⟨i,hi,he⟩ := prev x hx y hy h
      exact he.symm.trans_le (hb.asc (by omega) (by omega) (by omega))
    exact (Nat.mul_le_mul_left _ hsub).trans_lt he

theorem choose_scale (v : OK g a r) (hb : Book (arms g a) b) (hp : 0 < count g r) :
    Selected g a r (threshold g a b r) := by
  obtain ⟨hi,he,hf⟩ := trn v hb
  have hs := prev_sparse v hb hp hi he
  have hm := hs.fits v
  refine ⟨hp,arm_nonneg (hb.mem hi),hm,hs,?_⟩
  exact le_of_not_gt (fun e => Bool.false_ne_true (hf.symm.trans (decide_eq_true ⟨hm,e⟩)))

theorem Selected.narrow (s : Selected g a r t) :
    2*t < width g r := by
  have := s.fits
  have := nonempty s.positive
  linarith

end RealT4.Det
