import EF.Rules

/-! A coarser rule uses only two priority checkpoints and hence three
size classes for the minimum item. A first small item that passes an earlier
small-item bin must have been rejected by that bin. -/
namespace OBP.EF

def Three : Choice := fun x p b q =>
  ∀ u : ℝ, (u=2/9 ∨ u=1/3) → x.s ≤ u →
  ∀ c ∈ p ++ b :: q, Can c x → Small u c → Small u b

def Refused (b c : Bin) : Prop :=
  ∃ x ∈ b, x.s ≤ 1/3 ∧ 1 < vol c + x.s

def Across (b c : Bin) : Prop :=
  Small (1/3) b → Small (1/3) c → Refused b c ∨ Refused c b

def Strong (b c : Bin) : Prop :=
  1 < vol b + vol c ∧
  (Thin (2/9) b → Thin (2/9) c → False) ∧ Across b c

def TwoTests (A : Online) : Prop := ∀ xs, Valid xs → (A.run xs).Pairwise (AtCut Strong)

theorem Across.symm {b c : Bin} (h : Across b c) : Across c b :=
  fun hc hb => (h hb hc).symm

theorem Strong.symm {b c : Bin} (h : Strong b c) : Strong c b :=
  ⟨by rw [add_comm]; exact h.1,fun hc hb => h.2.1 hb hc,h.2.2.symm⟩

theorem AtCut.flip {b c : Bin} (h : AtCut Across b c) : AtCut Across c b :=
  fun t hc hb => (h t hb hc).symm

theorem across_left {b c : Bin} {x : Item} (old : AtCut Across b c)
    (hb : ∃ y ∈ b, y.a ≤ x.a) (pc : ∀ y ∈ c, y.a ≤ x.a)
    (pb : ∀ y ∈ b, y.a ≤ x.a) (pos : 0 < x.s)
    (pref : x.s ≤ 1/3 → Can c x → Small (1/3) c → Small (1/3) b) :
    AtCut Across (x ::ₘ b) c := by
  intro t ht hc
  have h := old t (ht.old hb) hc
  by_cases hx : x.a ≤ t
  · have eb := through_all (b:=b) (fun y hy => (pb y hy).trans hx)
    have ec := through_all (b:=c) (fun y hy => (pc y hy).trans hx)
    rw [eb,ec] at h
    rw [through_new hx,eb,ec]
    intro sb sc
    by_cases sm : Small (1/3) b
    · rcases h sm sc with ⟨y,hy,hs,hh⟩ | ⟨y,hy,hs,hh⟩
      · exact .inl ⟨y,Multiset.mem_cons_of_mem hy,hs,hh⟩
      exact .inr ⟨y,hy,hs,by rw [vol_cons]; linarith⟩
    have hs := sb.old.resolve_right sm
    exact .inl ⟨x,by simp,hs,lt_of_not_ge (fun h' =>
      sm (pref hs (Can.of_room hc hx le_rfl h') sc))⟩
  rwa [through_old hx]

theorem across_update {x : Item} {l r : List Bin} (move : Takes Three x l r)
    (pos : 0 < x.s) (hn : ∀ b ∈ l, b ≠ 0)
    (past : ∀ b ∈ l, ∀ y ∈ b, y.a ≤ x.a) (prev : l.Pairwise (AtCut Across)) :
    r.Pairwise (AtCut Across) := by
  cases move with
  | fresh l no =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,prev⟩
    intro c mc t ht hc
    have hx : x.a ≤ t := by simpa using ht.1
    rw [through_all (by simpa),through_all (fun y hy => (past c mc y hy).trans hx)]
    intro sm _
    exact .inl ⟨x,by simp,by simpa [Small] using sm,
      lt_of_not_ge (fun h => no c mc (Can.of_room hc hx le_rfl h))⟩
  | reuse p b q _ he =>
    have mb : b ∈ p ++ b :: q := by simp
    obtain ⟨y,hy⟩ := Multiset.exists_mem_of_ne_zero (hn _ mb)
    have hb : ∃ z ∈ b, z.a ≤ x.a := ⟨y,hy,past b mb y hy⟩
    have update (c) (mc : c ∈ p ++ b :: q) (old : AtCut Across b c) :=
      across_left old hb (past _ mc) (past _ mb) pos (fun hs => he _ (.inr rfl) hs c mc)
    obtain ⟨hl,hr,hcross⟩ := List.pairwise_append.mp prev
    obtain ⟨hq,tail⟩ := List.pairwise_cons.mp hr
    refine List.pairwise_append.mpr ⟨hl,List.pairwise_cons.mpr ⟨?_,tail⟩,?_⟩
    · exact fun c hc => update c (by simp [hc]) (hq c hc)
    intro c hc z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact (update c (by simp [hc]) (hcross _ hc _ (by simp)).flip).flip
    exact hcross _ hc _ (by simp [hz])

theorem across_history {A : Online} (hA : Obeys A Three) {xs : List Item} (hv : Valid xs) :
    (A.run xs).Pairwise (AtCut Across) := by
  induction xs with
  | nil => simp [A.nil]
  | cons x xs ih =>
    apply across_update (hA x xs hv) hv.2.2.2.1
      (fun b hb => (A.good hv.1 _ hb).1) _ (ih hv.1)
    intro b hb y hy
    apply hv.2.1 y
    change y ∈ (xs : Bin)
    rw [← A.contents hv.1]
    exact Multiset.mem_of_le (FF.subbin hb) hy

theorem tests_of_three {A : Online} (hA : Obeys A Three) : TwoTests A := by
  intro xs hv
  have ord : Prior Three (2/9) False :=
    fun x p b q hf hs => ⟨False.elim,fun _ => hf _ (.inl rfl) hs⟩
  apply combine_pairwise (link_history hA ord hv) (across_history hA hv)
  intro b c hp ha t hb hc
  have h := hp t hb hc
  exact ⟨h.1,fun sb sc => h.2 sb.1 sc.2 (.inr ⟨sb.2,sc.1⟩),ha t hb hc⟩

/- Bin rank depends only on the minimum item. -/
open Classical in
noncomputable def rank3 (b : Bin) : ℕ :=
  if Small (2/9) b then 0 else if Small (1/3) b then 1 else 2

def Classes : Choice := fun x p b q => ∀ c ∈ p ++ b :: q, Can c x → rank3 b ≤ rank3 c

theorem classes_possible : Possible Classes := by
  classical
  intro x l
  by_cases h : ∃ b ∈ l, Can b x
  · let F := l.toFinset.filter (fun b => Can b x)
    have mem (b : Bin) : b ∈ F ↔ b ∈ l ∧ Can b x := by simp [F]
    obtain ⟨b,hb,hc⟩ := h
    obtain ⟨a,ha,hm⟩ := F.exists_min_image rank3 ⟨b,(mem b).mpr ⟨hb,hc⟩⟩
    obtain ⟨ma,ca⟩ := (mem a).mp ha
    obtain ⟨p,q,e⟩ := List.append_of_mem ma
    rw [e]
    exact ⟨_,.reuse p a q ca (fun c hc cc => hm c ((mem c).mpr ⟨e.symm ▸ hc,cc⟩))⟩
  exact ⟨_,.fresh l (fun b hb hc => h ⟨b,hb,hc⟩)⟩

theorem classes_three {A : Online} (h : Obeys A Classes) : Obeys A Three := by
  intro x xs hv
  have s := h _ _ hv
  generalize A.run xs = l at s ⊢
  generalize A.run (x::xs) = r at s ⊢
  cases s with
  | fresh _ hn => exact .fresh _ hn
  | reuse p b q hc he =>
    refine .reuse p b q hc ?_
    intro u hu _ c mc hcan sm
    have hr := he c mc hcan
    unfold rank3 at hr
    by_contra hn
    rcases hu with rfl | rfl
    · rw [ite_eq_right hn,ite_eq_left sm] at hr
      split_ifs at hr <;> omega
    have hn' : ¬Small (2/9) b := fun g => hn (g.mono (by norm_num))
    rw [ite_eq_right hn',ite_eq_right hn] at hr
    split_ifs at hr <;> contradiction

end OBP.EF
