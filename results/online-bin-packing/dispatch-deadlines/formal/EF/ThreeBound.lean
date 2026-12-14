import EF.Three

/-! The first-small-item condition compensates for the missing middle
checkpoint. Only the group of five bins needs a new argument. -/
noncomputable section
namespace OBP.EF
open OBP.FF Multiset

theorem small_conflict {b c : Bin} (h : Across b c)
    (hb : Thin (1/3) b) (hc : Thin (1/3) c) : False := by
  rcases h hb.1 hc.1 with ⟨x,_,hs,hx⟩|⟨x,_,hs,hx⟩
  · linarith [hc.2]
  linarith [hb.2]

def Regular (b : Bin) :=
  2/3 < vol b ∧ vol b ≤ 13/18 ∧ ¬Small (2/9) b ∧ Small (5/18) b

theorem small_bound {b : Bin} (h : Regular b) {x : Item} (hx : x ∈ b) (hs : x.s ≤ 1/3) :
    x.s ≤ 5/18 := by
  obtain ⟨lo,hi,hn,⟨y,hy,hy'⟩⟩ := h
  have hp : ∀ z ∈ b, 2/9 < z.s := fun z hz => lt_of_not_ge (fun e => hn ⟨z,hz,e⟩)
  by_contra! big
  have hb := hp y hy
  obtain ⟨r,rfl⟩ := exists_cons_of_mem hx
  rcases mem_cons.mp hy with rfl|hy
  · linarith
  obtain ⟨s,rfl⟩ := exists_cons_of_mem hy
  simp only [vol_cons] at lo hi
  by_cases he : s = 0
  · rw [he,vol_zero] at lo; linarith
  obtain ⟨z,hz⟩ := exists_mem_of_ne_zero he
  have extra := hp z (mem_cons_of_mem (mem_cons_of_mem hz))
  have ps : Positive s :=
    fun a ha => by linarith [hp a (mem_cons_of_mem (mem_cons_of_mem ha))]
  linarith [item_le ps hz]

theorem regular_unique {b c : Bin} (h : Across b c) (hb : Regular b) (hc : Regular c) : False := by
  have sb := hb.2.2.2.mono (show (5:ℝ)/18 ≤ 1/3 by norm_num)
  have sc := hc.2.2.2.mono (show (5:ℝ)/18 ≤ 1/3 by norm_num)
  rcases h sb sc with ⟨x,hx,hs,he⟩|⟨x,hx,hs,he⟩
  · linarith [small_bound hb hx hs,hc.2.1]
  linarith [small_bound hc hx hs,hb.2.1]

theorem light_single {x : Item} {b : Bin} (hx : x ∈ b) (h : vol b < 4/9)
    (hn : ¬Small (2/9) b) : vol b = x.s := by
  obtain ⟨r,rfl⟩ := exists_cons_of_mem hx
  rw [vol_cons] at h ⊢
  by_cases he : r = 0
  · simp [he]
  obtain ⟨y,hy⟩ := exists_mem_of_ne_zero he
  have hb : ∀ z ∈ x ::ₘ r, 2/9 < z.s :=
    fun z hz => lt_of_not_ge (fun e => hn ⟨z,hz,e⟩)
  have ps : Positive r := fun a ha => by linarith [hb a (mem_cons_of_mem ha)]
  linarith [item_le ps hy,hb x (by simp),hb y (mem_cons_of_mem hy)]

theorem uniform_weight (l : List Marked) (a : ℝ) (h : ∀ x ∈ l, a ≤ vol x.bin) :
    (l.length:ℝ)*a ≤ weight l := by
  induction l with
  | nil => simp [weight]
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.forall_mem_cons.mp h
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,weight]
    linarith [ih hl]

theorem one_exception {l : List Marked} {P : Marked → Prop} (h : Unique P l)
    {a b : ℝ} (hab : a ≤ b) (ha : ∀ x ∈ l, a ≤ vol x.bin)
    (hb : ∀ x ∈ l, vol x.bin ≤ b → P x) : a+((l.length:ℝ)-1)*b ≤ weight l := by
  classical
  by_cases ex : ∃ x ∈ l, P x
  · obtain ⟨x,hx,hp⟩ := ex
    have e := List.perm_cons_erase hx
    have hu := (List.pairwise_cons.mp (h.permute e)).1
    have hi := uniform_weight (l.erase x) b (by
      intro y hy
      exact le_of_not_ge (fun hv => hu y hy hp (hb y (List.mem_of_mem_erase hy) hv)))
    rw [e.length_eq,List.length_cons,Nat.cast_add,Nat.cast_one,weight_perm e,weight]
    linarith [ha x hx]
  have hi := uniform_weight l b (fun y hy =>
    le_of_not_ge (fun hv => ex ⟨y,hy,hb y hy hv⟩))
  linarith

theorem four_others {l : List Marked} {P Q : Marked → Prop} (hp : Unique P l)
    (hq : Unique Q l) (hl : l.length = 4)
    (hc : ∀ x ∈ l, vol x.bin ≤ 13/18 → P x ∨ Q x) (m : ℝ)
    (hv : ∀ x ∈ l, 2/3 < vol x.bin ∧ 1 < m + vol x.bin) :
    28/9 ≤ m + weight l := by
  have g : l.Pairwise (fun x y => 2/3 + (1-m) ≤ vol x.bin + vol y.bin) := by
    apply hp.imp_of_mem
    intro x y hx hy _
    linarith [(hv _ hx).1,(hv _ hy).2]
  have h := floor_band _ _ _ _ _ hp hq hc g (by omega)
  rw [hl] at h
  norm_num at h
  linarith

theorem check_strong : Check Strong := by
  classical
  refine ⟨fun h => h.symm,fun h => h.1,fun h => h.2.1,fun h => small_conflict h.2.2,?_⟩
  intro l t seen ho hv hl ht five
  have sm (x : Marked) (hx : x ∈ l) : Small (1/3) (through x.bin t) := by
    refine ⟨x.w,(seen _ hx).mark,?_⟩
    have p := List.perm_cons_erase hx
    have h := most_big _ (List.pairwise_cons.mp (ht.permute p)).2
    have len := p.length_eq
    rw [List.length_cons] at len
    rw [show (l.erase x).length = 4 by omega] at h
    rw [marks_perm p,marks,vol_cons] at hv
    norm_num at h
    linarith
  have low : Unique (fun x => vol (through x.bin t) ≤ 2/3) l := by
    apply ho.imp_of_mem
    intro x y hx hy h sx sy
    exact small_conflict h.2.2 ⟨sm x hx,by linarith⟩ ⟨sm y hy,by linarith⟩
  by_cases bound : ∀ x ∈ l, 4/9 ≤ vol (through x.bin t)
  · have bd (x) (hx : x ∈ l) : 4/9 ≤ vol x.bin := (bound x hx).trans (x.trunc t)
    have we := one_exception low (b:=2/3) (by norm_num) bd
      (fun x _ h => (x.trunc t).trans h)
    rw [← five] at we
    norm_num at we
    linarith
  push Not at bound
  obtain ⟨x,hx,hx'⟩ := bound
  have p := List.perm_cons_erase hx
  let l' := l.erase x
  have len : l'.length = 4 := by
    have he := p.length_eq
    rw [List.length_cons] at he
    dsimp [l']; omega
  have pair := (p.pairwise_iff (fun h => Strong.symm h)).mp ho
  obtain ⟨rel,tail⟩ := List.pairwise_cons.mp pair
  have vel (y : Marked) (hy : y ∈ l') :
      2/3 < vol (through y.bin t) ∧ 1 < vol (through x.bin t) + vol (through y.bin t) :=
    ⟨lt_of_not_ge ((List.pairwise_cons.mp (low.permute p)).1 y hy (by linarith)),(rel y hy).1⟩
  have estimates (y : Marked) (hy : y ∈ l') :
      2/3 < vol y.bin ∧ 1 < vol x.bin + vol y.bin :=
    ⟨(vel y hy).1.trans_le (y.trunc t),by linarith [(vel y hy).2,x.trunc t,y.trunc t]⟩
  have onlyOne : Unique (fun y => Regular (through y.bin t)) l' :=
    tail.imp (fun h => regular_unique h.2.2)
  have tiny : Unique (fun y => Small (2/9) (through y.bin t)) l := by
    apply ho.imp_of_mem
    intro a b ma mb h ha hb
    exact h.2.1 ⟨ha,by linarith [a.trunc t,hl _ ma]⟩ ⟨hb,by linarith [b.trunc t,hl _ mb]⟩
  have big := two_large ht five hv
  have aux (y : Marked) (hy : y ∈ l') (hs : vol y.bin ≤ 13/18)
      (hn : ¬Small (2/9) (through y.bin t)) (hm : ¬5/18 < y.w.s) :
      Regular (through y.bin t) :=
    ⟨(vel y hy).1,(y.trunc t).trans hs,hn,y.w,
      (seen _ (List.mem_of_mem_erase hy)).mark,le_of_not_gt hm⟩
  rw [weight_perm p,weight]
  by_cases tx : Small (2/9) (through x.bin t)
  · apply four_others onlyOne (List.pairwise_cons.mp (big.permute p)).2 len _ _ estimates
    intro y hy hs
    exact or_iff_not_imp_right.mpr (aux y hy hs
      ((List.pairwise_cons.mp (tiny.permute p)).1 y hy tx))
  by_cases bx : 5/18 < x.w.s
  · apply four_others onlyOne (List.pairwise_cons.mp (tiny.permute p)).2 len _ _ estimates
    intro y hy hs
    exact or_iff_not_imp_right.mpr (fun sy => aux y hy hs sy
      ((List.pairwise_cons.mp (big.permute p)).1 y hy bx))
  have ex := light_single (seen _ hx).mark hx' tx
  have tall : ∀ y ∈ l', 13/18 ≤ vol y.bin := by
    intro y hy
    linarith [(vel y hy).2,y.trunc t]
  have hsum := uniform_weight l' _ tall
  rw [len] at hsum
  norm_num at hsum
  have ne : l' ≠ [] := by intro e; simp [e] at len
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ ne
  change 28/9 ≤ vol x.bin + weight l'
  linarith [(estimates y hy).2,hl y (List.mem_of_mem_erase hy)]

theorem two_test_bound {A : Online} (h : TwoTests A) (xs : List Item) (hv : Valid xs) :
    7*(cost A xs:ℝ) ≤ 7*opt xs + 9*vol (xs : Bin) := by_check check_strong h xs hv

theorem three_bound {A : Online} (h : Obeys A Three) (xs : List Item) (hv : Valid xs) :
    7*(cost A xs:ℝ) ≤ 16*opt xs := by
  linarith only [two_test_bound (tests_of_three h) xs hv,(opt_pack hv).volume]

theorem classes_bound : (∃ A, Obeys A Classes) ∧
    ∀ A, Obeys A Classes → ∀ xs, Valid xs → 7*(cost A xs:ℝ) ≤ 16*opt xs :=
  ⟨⟨_,obeys_make classes_possible⟩,fun _ h => three_bound (classes_three h)⟩

end OBP.EF
