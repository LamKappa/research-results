import Candidate.Dispatch.Clock

/-! Recover single-item placement from conservation and monotone cargo.
We prove this simultaneously for the list of live bins and for the list
with all earlier deliveries retained. -/
namespace OBP.Dispatch
open Multiset
variable {s r : Schedule} {t : ℝ} {x : Item}

theorem Complete.empty (h : Complete [] s) : s = [] := by
  by_contra hs
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ hs
  exact (h.2 b hb).1 (cargo_zero.mp h.1 b hb)

theorem Persists.growth (h : Persists t s r) : cargo s ≤ cargo r := by
  induction h with
  | more => exact Multiset.zero_le _
  | keep hb _ _ ih => simpa only [cargo_cons] using add_le_add hb ih

private theorem same_parts {a b c d : Bin} (ha : a ≤ c) (hb : b ≤ d)
    (e : c+d = a+b) : c = a ∧ d = b := by
  have l : c+b ≤ a+b := (add_le_add (le_refl c) hb).trans_eq e
  have r' : a+d ≤ a+b := (add_le_add ha (le_refl d)).trans_eq e
  exact ⟨le_antisymm (Multiset.add_le_add_iff_right.mp l) ha,
    le_antisymm (Multiset.add_le_add_iff_left.mp r') hb⟩

private theorem single_change {a b c d : Bin} (ha : a ≤ c) (hb : b ≤ d)
    (e : c+d = x ::ₘ (a+b)) :
    (c = a ∧ d = x ::ₘ b) ∨ (c = x ::ₘ a ∧ d = b) := by
  obtain ⟨u,eu⟩ := Multiset.le_iff_exists_add.mp ha
  obtain ⟨v,ev⟩ := Multiset.le_iff_exists_add.mp hb
  have eq : u+v = {x} := by
    have eq' : (a+b)+(u+v) = (a+b)+{x} := by
      rw [← add_add_add_comm,← eu,← ev,e,add_comm (a+b),singleton_add]
    exact add_left_cancel eq'
  rcases Multiset.le_singleton.mp (show u ≤ ({x} : Bin) by
    rw [← eq]; exact Multiset.le_add_right _ _) with hu|hu
  · rw [hu,zero_add] at eq
    left
    rw [eu,ev,hu,eq,add_zero,add_comm b,singleton_add]
    exact ⟨rfl,rfl⟩
  · have hv : v = 0 := add_left_cancel (show u+v = u+0 by rw [eq,hu,add_zero])
    right
    rw [eu,ev,hu,hv,add_zero,add_comm a,singleton_add]
    exact ⟨rfl,rfl⟩

/-- Reverse because the library stores bins newest first. -/
def project (keep : Trip → Bool) (s : Schedule) :=
  (loads (s.filter keep)).reverse

private theorem same_flag {b c : Trip} {keep : Trip → Bool}
    (accept : ∀ z, t ≤ z.time → keep z = true)
    (fixed : b.time < t ∨ c.time < t → b = c) : keep b = keep c := by
  by_cases h : b.time < t ∨ c.time < t
  · rw [fixed h]
  push Not at h
  rw [accept b h.1,accept c h.2]

private theorem no_additions {keep : Trip → Bool}
    (accept : ∀ z, t ≤ z.time → keep z = true) (h : Persists t s r)
    (nz : ∀ z ∈ r, z.goods ≠ 0) (he : cargo r = cargo s) :
    project keep r = project keep s := by
  induction h with
  | more r _ =>
    have empty : r = [] := by
      by_contra hr
      obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ hr
      exact nz z hz (cargo_zero.mp he z hz)
    rw [empty]
  | @keep b c p q le fixed rest ih =>
    rw [cargo_cons,cargo_cons] at he
    obtain ⟨heq,hrest⟩ := same_parts le rest.growth he
    have tail := ih (fun z hz => nz z (List.mem_cons_of_mem _ hz)) hrest
    have same := same_flag accept fixed
    cases hk : keep b <;> simp [project,loads] at tail <;>
      simp [project,loads,← same,hk,heq,tail]

private theorem append_old {l k : List Bin} (z : Bin) (h : Step x l k) :
    Step x (l++[z]) (k++[z]) := by
  cases h with
  | fresh => exact .fresh _
  | reuse p b q hc => simpa using Step.reuse p b (q++[z]) hc

/-- Any filter retaining all bins still present gives a legal placement.
In particular we may erase *all* departed bins, or retain all archive rows. -/
theorem Persists.placement (h : Persists x.a s r)
    (old : ∀ a ∈ s, Safe a) (new : ∀ b ∈ r, b.goods ≠ 0 ∧ Safe b)
    (e : cargo r = x ::ₘ cargo s)
    (keep : Trip → Bool) (accept : ∀ z, x.a ≤ z.time → keep z = true) :
    Step x (project keep s) (project keep r) := by
  induction h with
  | more q hq =>
    cases q with
    | nil => simp at e
    | cons b bs =>
      rw [cargo_cons,cargo_nil] at e
      have sub : b.goods ≤ ({x} : Bin) := (Multiset.le_add_right _ _).trans_eq e
      have hb := (Multiset.le_singleton.mp sub).resolve_left (new b (by simp)).1
      have hbs : cargo bs = 0 :=
        add_left_cancel (show b.goods+cargo bs = b.goods+0 by rw [e,hb,add_zero]; rfl)
      have empty : bs = [] := by
        by_contra ne
        obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ ne
        exact (new z (by simp [hz])).1 (cargo_zero.mp hbs z hz)
      have hk := accept b (hq b (by simp))
      subst bs
      simpa [project,hk,loads,hb] using Step.fresh (x:=x) []
  | @keep b c p q le fixed rest ih =>
    rw [cargo_cons,cargo_cons] at e
    obtain ⟨hb,hp⟩ := List.forall_mem_cons.mp old
    obtain ⟨hc,hq⟩ := List.forall_mem_cons.mp new
    rcases single_change le rest.growth e with ⟨same,more⟩ | ⟨more,same⟩
    · have hi := ih hp hq more
      have heq := same_flag accept fixed
      cases hk : keep b
      · simpa [project,loads,← heq,hk] using hi
      · simpa [project,loads,← heq,hk,same] using append_old b.goods hi
    · have ne : b ≠ c := by
        intro eq
        rw [eq] at more
        have absurd := congrArg Multiset.card more
        rw [card_cons] at absurd
        omega
      have active : x.a ≤ b.time := le_of_not_gt (fun ht => ne (fixed (.inl ht)))
      have kb := accept b active
      have kc := accept c (le_of_not_gt (fun ht => ne (fixed (.inr ht))))
      have can : Can b.goods x := by
        have cap := hc.2.1
        rw [more,vol_cons,add_comm] at cap
        exact ⟨cap,fun z hz => active.trans (hb.2 z hz).2⟩
      have tail := no_additions accept rest (fun z hz => (hq z hz).1) same
      have base := Step.reuse (project keep p) b.goods [] can
      simp only [project,loads] at tail base
      simpa [project,loads,kb,kc,more,tail] using base

theorem Rule.update {η : ℝ} (A : Rule η) {xs} (h : Param.Input η (x :: xs))
    (keep : Trip → Bool) (accept : ∀ z, x.a ≤ z.time → keep z = true) :
    Step x (project keep (A.plan xs (prior h))) (project keep (A.plan (x::xs) h)) := by
  have old := A.valid xs (prior h)
  have new := A.valid _ h
  exact (A.causal x xs h).placement (fun b hb => (old.2 b hb).2) new.2
    (by rw [old.1,new.1]; rfl) keep accept

/-- Physical action, without archive rows and in order of first use. -/
def Receives (x : Item) (a b : List Bin) : Prop :=
  b = a ++ [{x}] ∨ ∃ p c q, a = p ++ c :: q ∧ b = p ++ (x ::ₘ c) :: q ∧ vol c + x.s ≤ 1

theorem Rule.arrival {η : ℝ} (A : Rule η) {xs} (h : Param.Input η (x :: xs)) :
    Receives x (loads (live x.a (A.plan xs (prior h))))
      (loads (live x.a (A.plan (x::xs) h))) := by
  have hu := A.update h (fun b => decide (x.a ≤ b.time)) (fun _ hz => decide_eq_true hz)
  suffices ∀ a b : List Bin, Step x a b → Receives x a.reverse b.reverse by
    simpa only [project,live,List.reverse_reverse] using this _ _ hu
  intro a b hs
  cases hs with
  | fresh => exact .inl (by rw [List.reverse_cons])
  | reuse p c q hc =>
    exact .inr ⟨q.reverse,c,p.reverse,by simp,by simp,hc.1⟩

end OBP.Dispatch
