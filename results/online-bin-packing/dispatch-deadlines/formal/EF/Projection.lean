import EF.Structural
import EF.Batch

noncomputable section
namespace OBP.EF.Batch
open OBP.FF Multiset

def view (t : ℝ) (b : Bin) := bag (through b t)

def Project (P : Pref) (l : List Bin) : Prop :=
  ∀ t (r : List Bin), r.Sublist l → (∀ b ∈ r, Here b t) → Plain P (r.map (view t))

theorem project_step {P : Pref} {l r : List Bin} {x : Item}
    (s : Takes (select P) x l r) (hx : 0 < x.s) (hs : x.s ≤ 1)
    (prev : Project P l) (hh : ∀ b ∈ l, b ≠ 0 ∧ ∀ y ∈ b, y.a ≤ x.a) : Project P r := by
  intro t v sub live
  have eq {c : Bin} (hc : c ∈ l) (ht : x.a ≤ t) :
      view t c = bag c := by
    unfold view
    rw [through_all (fun y hy => ((hh _ hc).2 _ hy).trans ht)]
  cases s with
  | fresh l no =>
    rcases List.sublist_cons_iff.mp sub with h | ⟨u,rfl,hu⟩
    · exact prev t _ h live
    obtain ⟨ct,cu⟩ := List.forall_mem_cons.mp live
    have ht : x.a ≤ t := by simpa using ct.1
    have ee : view t {x} = {x.s} := by
      unfold view; rw [through_all (by simpa)]; simp [bag]
    rw [List.map_cons,ee]
    apply Plain.fresh (prev t _ hu cu) hx hs
    intro z hz
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    rw [eq (hu.subset hb) ht]
    exact lt_of_not_ge (fun hv => no b (hu.subset hb)
      ⟨hv,fun y hy => ht.trans ((cu b hb).2 _ hy)⟩)
  | reuse p b q can pref =>
    obtain ⟨a,c,rfl,ha,hc⟩ := List.sublist_append_iff.mp sub
    rcases List.sublist_cons_iff.mp hc with h | ⟨d,rfl,hd⟩
    · exact prev t _ (ha.append (h.cons b)) live
    obtain ⟨la,hb,ld⟩ := (show (∀ z ∈ a, Here z t) ∧ Here (x ::ₘ b) t ∧ ∀ z ∈ d, Here z t by
      simpa only [List.forall_mem_append,List.forall_mem_cons] using live)
    have mb : b ∈ p ++ b :: q := by simp
    obtain ⟨i,hi⟩ := exists_mem_of_ne_zero (hh b mb).1
    have lb := hb.old ⟨i,hi,(hh _ mb).2 _ hi⟩
    have old := prev t _ (ha.append (hd.cons_cons b))
      (List.forall_mem_append.mpr ⟨la,List.forall_mem_cons.mpr ⟨lb,ld⟩⟩)
    rw [List.map_append,List.map_cons] at old ⊢
    by_cases ht : x.a ≤ t
    · have ee : view t (x ::ₘ b) = x.s ::ₘ bag b := by
        unfold view
        rw [through_new ht,through_all (fun y hy => ((hh _ mb).2 _ hy).trans ht)]
        simp [bag]
      rw [eq mb ht] at old
      rw [ee]
      apply Plain.reuse old hx hs can.1
      · intro w hw
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
        rw [eq (List.mem_append_left _ (ha.subset hz)) ht]
        intro fit
        exact pref.1 z (ha.subset hz) ⟨fit,fun y hy => ht.trans ((la z hz).2 y hy)⟩
      intro w hw
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
      rw [eq (List.mem_append_right _ (List.mem_cons_of_mem _ (hd.subset hz))) ht]
      intro fit
      exact pref.2 z (hd.subset hz) ⟨fit,fun y hy => ht.trans ((ld z hz).2 y hy)⟩
    have ee : view t (x ::ₘ b) = view t b := by unfold view; rw [through_old ht]
    rwa [ee]

theorem projection {P : Pref} {A : Online} (h : Obeys A (select P)) {xs} (hv : Valid xs) :
    Project P (A.run xs) := by
  induction xs with
  | nil =>
    rw [A.nil]
    intro t r hr _
    have : r = [] := by simpa using hr
    rw [this,List.map_nil]; exact .nil
  | cons x xs ih =>
    apply project_step (h x xs hv) hv.2.2.2.1 hv.2.2.2.2 (ih hv.1)
    intro b hb
    refine ⟨(A.good hv.1 b hb).1,?_⟩
    intro y hy
    apply hv.2.1 y
    change y ∈ (xs : Bin)
    rw [← A.contents hv.1]
    exact mem_of_le (subbin hb) hy

theorem label_group (l : List Marked) {t : ℝ} (hc : Covers (marks l) t) :
    ∃ W : Bag, Label ((l.map Marked.bin).map (view t)) (bag (marks l)) W ∧
      (bag (marks l)).sum+W.sum ≤ weight l := by
  induction l with
  | nil => exact ⟨0,by simpa [marks,bag] using Label.nil,by simp [marks,bag,weight]⟩
  | cons x l ih =>
    obtain ⟨ht,hl⟩ := common_cons.mp hc
    obtain ⟨W,label,le⟩ := ih hl
    have hm : x.w.s ∈ view t x.bin :=
      mem_map_of_mem _ (mem_filter.mpr ⟨x.mem,ht.1⟩)
    obtain ⟨r,he⟩ := exists_cons_of_mem hm
    have sum : (view t x.bin).sum ≤ vol x.bin := x.trunc t
    rw [he,sum_cons] at sum
    have eq : bag (marks (x::l)) = x.w.s ::ₘ bag (marks l) := by simp [bag,marks]
    rw [List.map_cons,List.map_cons,eq,he]
    refine ⟨r+W,.cons label,?_⟩
    rw [sum_cons,sum_add,weight]
    linarith

theorem Project.sub {P : Pref} {l k : List Bin} (h : Project P l) (hs : k.Sublist l) :
    Project P k := fun t r hr => h t r (hr.trans hs)

theorem covered {P : Pref} (hp : Test P) (l : List Marked)
    (ho : Project P (l.map Marked.bin)) (hf : Fits (marks l)) :
    7*(l.length:ℝ) ≤ 7+9*weight l := by
  obtain ⟨hv,t,hc⟩ := hf
  have plain := ho t _ (.refl _) (by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    exact (mark_prod _ _ hc x hx).here)
  obtain ⟨W,lab,small⟩ := label_group l hc
  have ht := hp _ _ _ plain lab hv
  rw [List.length_map,List.length_map] at ht
  linarith

theorem total {P : Pref} (test : Test P) {n : ℕ} {s : Bin} (h : Pack n s) (hp : Positive s)
    (l : List Marked) (ho : Project P (l.map Marked.bin)) (hm : marks l ≤ s) :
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
        t,fun x hx => ht x (mem_of_le sa hx)⟩
    have hi := ih (positive_sub hp (le_add_left _ _)) c (ho.sub (hc.map _)) sc
    rw [hl,hw,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    linarith [covered test a (ho.sub (ha.map _)) fit]

theorem upper {P : Pref} {A : Online} (act : Obeys A (select P)) (h : Test P)
    (xs : List Item) (hv : Valid xs) :
    7*(cost A xs:ℝ) ≤ 7*opt xs + 9*vol (xs : Bin) := by
  have hp := positive_input hv
  obtain ⟨l,hl,hm,hw⟩ := mark_all (A.run xs)
    (fun b hb => (A.good hv b hb).1) (by rw [A.contents hv]; exact hp)
  have ho := projection act hv
  rw [← hl] at ho
  rw [A.contents hv] at hm hw
  have hc := total h (opt_pack hv) hp l ho hm
  rw [cost,← hl,List.length_map,← hw]
  exact hc

end OBP.EF.Batch
