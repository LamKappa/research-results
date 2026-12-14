import EF.Bands

noncomputable section
namespace OBP.EF
open OBP.FF

def Together (t : ℝ) (x : Marked) : Prop := x.w.a ≤ t ∧ t ≤ x.w.d
theorem Together.here {x t} (h : Together t x) : Here x.bin t :=
  ⟨⟨x.w,x.mem,h.1⟩,fun y hy => h.2.trans (x.early y hy)⟩

theorem Together.mark {x t} (h : Together t x) : x.w ∈ through x.bin t :=
  Multiset.mem_filter.mpr ⟨x.mem,h.1⟩

theorem Together.thin {x t u} (h : Together t x) (hs : x.w.s ≤ u)
    (hv : vol x.bin + u ≤ 1) : Thin u (through x.bin t) :=
  ⟨⟨_,h.mark,hs⟩,by linarith [x.trunc t]⟩

theorem mark_prod (l : List Marked) (t : ℝ) (h : Covers (marks l) t) :
    ∀ x ∈ l, Together t x := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := common_cons.mp h
    exact List.forall_mem_cons.mpr ⟨hx,ih hl⟩

theorem marked_pair {l : List Marked} (hv : vol (marks l) ≤ 1) :
    l.Pairwise (fun x y => x.w.s + y.w.s ≤ 1) := by
  have bound (s : List Marked) (x : Marked) (hx : x ∈ s) : x.w.s ≤ vol (marks s) := by
    induction s with
    | nil => contradiction
    | cons a s ih =>
      rw [marks,vol_cons]
      rcases List.mem_cons.mp hx with rfl|hx
      · have pos (r : List Marked) : 0 ≤ vol (marks r) := by
          induction r with
          | nil => simp [marks]
          | cons z r hz => rw [marks,vol_cons]; linarith [z.pos _ z.mem]
        linarith [pos s]
      linarith [ih hx,a.pos _ a.mem]
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    rw [marks,vol_cons] at hv
    exact List.pairwise_cons.mpr ⟨fun x hx => by linarith [bound l x hx],
      ih (by linarith [a.pos _ a.mem])⟩

theorem singleton_or_thin {t : ℝ} {x : Marked} (h : Together t x) (low : vol x.bin ≤ 2/3) :
    Thin (1/3) (through x.bin t) ∨ vol (through x.bin t) = x.w.s := by
  have cut := x.trunc t
  by_cases sm : Small (1/3) (through x.bin t)
  · exact .inl ⟨sm,by linarith⟩
  right
  obtain ⟨r,he⟩ := Multiset.exists_cons_of_mem h.mark
  have hp := positive_sub x.pos (Multiset.filter_le (fun y => y.a ≤ t) x.bin)
  change Positive (through x.bin t) at hp
  have big : ∀ z ∈ through x.bin t, 1/3 < z.s :=
    fun z hz => lt_of_not_ge (fun hs => sm ⟨z,hz,hs⟩)
  have hmark := big x.w h.mark
  rw [he] at hp big
  rw [he,vol_cons] at cut ⊢
  by_cases hn : r = 0
  · simp [hn]
  obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero hn
  have hh := item_le (positive_sub hp (Multiset.le_cons_self _ _)) hz
  linarith [big z (Multiset.mem_cons_of_mem hz)]

def LinkAt (R : Bin → Bin → Prop) (t : ℝ) (x y : Marked) : Prop :=
  R (through x.bin t) (through y.bin t)

structure Check (R : Bin → Bin → Prop) : Prop where
  flip : ∀ {b c}, R b c → R c b
  meet : ∀ {b c}, R b c → 1 < vol b + vol c
  tiny : ∀ {b c}, R b c → Thin (2/9) b → Thin (2/9) c → False
  small : ∀ {b c}, R b c → Thin (1/3) b → Thin (1/3) c → False
  five : ∀ (l : List Marked) {t : ℝ}, (∀ x ∈ l, Together t x) →
    l.Pairwise (LinkAt R t) → vol (marks l) ≤ 1 → (∀ x ∈ l, vol x.bin < 7/9) →
    Unique Tiny l → 5 = l.length → 28/9 ≤ weight l

theorem safe_check : Check Safe := by
  refine ⟨fun h => h.symm,fun h => h.1,fun h => h.2 _ (.inl rfl),
    fun h => h.2 _ (.inr (.inr rfl)),?_⟩
  intro l t seen ho hv _ ht five
  have pair : l.Pairwise (fun x y => 1 < vol x.bin + vol y.bin) :=
    ho.imp (fun {x y} h => by linarith only [h.1,x.trunc t,y.trunc t])
  have rare : Unique (fun x => Thin (5/18) (through x.bin t)) l :=
    ho.imp (fun h => h.2 _ (.inr (.inl rfl)))
  have hf := band (13/18) _ _ _ rare (two_large ht five hv)
      (fun x hx h => by
        by_cases hh : x.w.s ≤ 5/18
        · exact .inl ((seen _ hx).thin hh (by linarith))
        exact .inr (lt_of_not_ge hh)) pair (by omega)
  rw [← five] at hf
  norm_num at hf
  linarith

variable {R : Bin → Bin → Prop}

theorem restricted (cert : Check R) (l : List Marked) {t : ℝ} (hc : Covers (marks l) t)
    (ho : l.Pairwise (LinkAt R t)) (hv : vol (marks l) ≤ 1)
    (hl : ∀ x ∈ l, vol x.bin < 7/9) :
    7 * (l.length:ℝ) ≤ 7 + 9 * weight l := by
  have seen := mark_prod _ _ hc
  have pair : l.Pairwise (fun x y => 1 < vol x.bin + vol y.bin) :=
    ho.imp (fun {x y} h => by linarith only [cert.meet h,x.trunc t,y.trunc t])
  have rare : Unique (fun x => Thin (1/3) (through x.bin t)) l :=
    ho.imp (fun h => cert.small h)
  have ht : Unique Tiny l := by
    apply ho.imp_of_mem
    intro x y hx hy h sx sy
    exact cert.tiny h ((seen _ hx).thin sx (by linarith [hl x hx]))
      ((seen _ hy).thin sy (by linarith [hl y hy]))
  have le : (l.length:ℝ) < 6 := by linarith [most_big _ ht]
  have lt6 : l.length < 6 := by exact_mod_cast le
  by_cases short : l.length ≤ 1
  · have h0 : 0 ≤ weight l := by
      clear * - l
      induction l with
      | nil => exact le_rfl
      | cons a l ih => rw [weight]; linarith [volume_nonneg a.pos]
    have bound : (l.length:ℝ) ≤ 1 := by exact_mod_cast short
    linarith
  by_cases five : 5 = l.length
  · have hf := cert.five l seen ho hv hl ht five
    rw [← five]
    norm_num
    linarith
  have us : Unique (fun x => vol (through x.bin t) = x.w.s) l := by
    apply combine_pairwise ho (marked_pair hv)
    intro x y h h' hx hy
    linarith only [cert.meet h,h',hx,hy]
  have h2 := band (2/3) _ _ _ rare us
    (fun x hx h => singleton_or_thin (seen _ hx) h) pair (by omega)
  have len : (l.length:ℝ) ≤ 4 := by exact_mod_cast (show l.length ≤ 4 by omega)
  linarith

theorem scale_group (cert : Check R) (l : List Marked)
    (ho : l.Pairwise (fun x y => AtCut R x.bin y.bin)) (hf : Fits (marks l)) :
    7*(l.length:ℝ) ≤ 7+9*weight l := by
  classical
  obtain ⟨hv,t,hc⟩ := hf
  have seen := mark_prod _ _ hc
  have hg : l.Pairwise (LinkAt R t) :=
    ho.imp_of_mem (fun {x y} hx hy h => h t (seen x hx).here (seen y hy).here)
  clear ho seen
  suffices ∀ n, l.length ≤ n → 7*(l.length:ℝ) ≤ 7+9*weight l from this _ le_rfl
  intro n
  induction n generalizing l with
  | zero =>
    intro he
    rw [show l = [] from List.eq_nil_of_length_eq_zero (by omega)]
    norm_num [weight]
  | succ n ih =>
    intro hl
    by_cases low : ∀ x ∈ l, vol x.bin < 7/9
    · exact restricted cert l hc hg hv low
    push Not at low
    obtain ⟨x,hx,high⟩ := low
    have perm := List.perm_cons_erase hx
    have len := perm.length_eq
    rw [List.length_cons] at len
    rw [marks_perm perm,marks,vol_cons] at hv
    rw [marks_perm perm,common_cons] at hc
    have hp := (perm.pairwise_iff (fun h => cert.flip h)).mp hg
    have hi := ih (l.erase x) (by linarith [x.pos _ x.mem]) hc.2
      (List.pairwise_cons.mp hp).2 (by omega)
    rw [len,Nat.cast_add,Nat.cast_one,weight_perm perm,weight]
    linarith

theorem total (cert : Check R) {n : ℕ} {s : Bin} (h : Pack n s) (hp : Positive s) (l : List Marked)
    (ho : l.Pairwise (fun x y => AtCut R x.bin y.bin)) (hm : marks l ≤ s) :
    7*(l.length:ℝ) ≤ 7*n+9*weight l := by
  induction h generalizing l with
  | nil =>
    cases l with
    | nil => simp [weight]
    | cons x l => simp [marks] at hm
  | @add n s b hf _ ih =>
    obtain ⟨a,c,ha,hc,sa,sc,hl,hw⟩ := split_marks l b s hm
    obtain ⟨hv,t,ht⟩ := hf
    have fit : Fits (marks a) :=
      ⟨(volume_le (positive_sub hp (Multiset.le_add_right _ _)) sa).trans hv,
        t,fun x hx => ht x (Multiset.mem_of_le sa hx)⟩
    have hi := ih (positive_sub hp (Multiset.le_add_left _ _)) c (ho.sublist hc) sc
    rw [hl,hw,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    linarith [scale_group cert a (ho.sublist ha) fit]

theorem by_check (cert : Check R) {A : Online}
    (h : ∀ xs, Valid xs → (A.run xs).Pairwise (AtCut R)) (xs : List Item) (hv : Valid xs) :
    7*(cost A xs:ℝ) ≤ 7*opt xs + 9*vol (xs : Bin) := by
  have hp := positive_input hv
  obtain ⟨l,hl,hm,hw⟩ := mark_all (A.run xs)
    (fun b hb => (A.good hv b hb).1) (by rw [A.contents hv]; exact hp)
  have ho := h xs hv
  rw [← hl,List.pairwise_map] at ho
  rw [A.contents hv] at hm hw
  have hc := total cert (opt_pack hv) hp l ho hm
  rw [cost,← hl,List.length_map,← hw]
  exact hc

theorem structure_bound {A : Online} (h : Protected A) (xs : List Item) (hv : Valid xs) :
    7*(cost A xs:ℝ) ≤ 7*opt xs + 9*vol (xs : Bin) := by
  exact by_check safe_check h xs hv

theorem optimal_upper {A : Online} (h : Protected A) (xs : List Item) (hv : Valid xs) :
    7*(cost A xs:ℝ) ≤ 16*opt xs := by
  linarith only [structure_bound h xs hv,(opt_pack hv).volume]

end OBP.EF
