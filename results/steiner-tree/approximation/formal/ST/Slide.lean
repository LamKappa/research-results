import ST.Batch

/-! Simultaneous slides preserve all terminal connections, on the very
same edge IDs. This also works when several slides share an outside vertex. -/
namespace ST
open KSum Physical
variable {V I : Type} [DecidableEq I]
    {G G' : Network V I} {S F J : Finset I} {T : Finset V}

def internal (G : Network V I) (S : Finset I) (T : Finset V) :=
  ∀ e ∈ S, (G.ends e).1 ∈ T ∧ (G.ends e).2 ∈ T

theorem quota_one (nt : T.Nonempty) : Quota G S T 1 ↔ spans G S T := by
  constructor
  · rintro ⟨R,hr,card⟩ u hu v hv
    obtain ⟨s,hs,xs⟩ := hr.covers u hu
    obtain ⟨t,ht,yt⟩ := hr.covers v hv
    have eq := Finset.card_le_one.mp card.le s hs t ht
    exact xs.trans (eq.symm ▸ rev yt)
  · intro h
    obtain ⟨t,ht⟩ := nt
    refine ⟨{t},⟨by simpa, fun u hu => ⟨t,by simp,h u hu t ht⟩,?_⟩,by simp⟩
    intro a ha b hb _
    exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm

theorem spans_rank (nt : T.Nonempty) (ends : internal G S T)
    (size : S.card = T.card - 1) :
    Forest G S ↔ spans G S T := by
  constructor
  · intro h
    obtain ⟨k, hk, eq⟩ := forest_card_quota G S T h ends
    have := Finset.card_pos.mpr nt
    exact (quota_one nt).mp ((show k = 1 by omega) ▸ hk)
  · intro h
    obtain ⟨F,hF,hf,hc⟩ := forest_trim_rank G ends (le_refl 1) (Finset.card_pos.mpr nt)
      ((quota_one nt).mpr h)
    have he := Finset.eq_of_subset_of_card_le hF (hc.trans size.symm).ge
    exact he ▸ hf

def Slides (G G' : Network V I) (F : Finset I) : Prop :=
  ∀ b ∈ F, G'.ends b = G.ends b ∨
    ∃ a ∈ F, G'.ends a = G.ends a ∧ (G.ends b).2 = (G.ends a).1 ∧
      G'.ends b = ((G.ends b).1,(G.ends a).2)

theorem Slides.lift (ch : Slides G G' F) {x y : V} (h : Reach G F x y) :
    Reach G' F x y := by
  refine lift_witness_reach G' G ?_ h
  intro b hb
  have pb := step (G := G') hb
  rcases ch b hb with eq | ⟨a,ha,eq,join,new⟩
  · rwa [eq] at pb
  · have pa := step (G := G') ha
    rw [eq] at pa
    rw [new] at pb
    rw [join]
    exact pb.trans (rev pa)

omit [DecidableEq I] in
theorem Slides.ends (ch : Slides G G' F) (en : internal G F T) :
    internal G' F T := by
  intro b hb
  rcases ch b hb with eq | ⟨a,ha,_,_,eq⟩
  · rw [eq]; exact en b hb
  · rw [eq]; exact ⟨(en b hb).1, (en a ha).2⟩

theorem Slides.tree (ch : Slides G G' F) (nt : T.Nonempty) (en : internal G F T)
    (size : F.card = T.card - 1) (h : Forest G F) :
    Forest G' F ∧ internal G' F T ∧ spans G' F T := by
  have sn : spans G' F T :=
    fun _ hx _ hy => ch.lift ((spans_rank nt en size).mp h _ hx _ hy)
  exact ⟨(spans_rank nt (ch.ends en) size).mpr sn,ch.ends en,sn⟩

theorem switched_tree {M : Type} [DecidableEq M] {U : Finset V}
    (orig : Forest G S) (diff : Disjoint S J)
    (cover : internal G J U) (conn : spans G J U)
    (sub : U ⊆ T) (en : internal G S T) (nt : T.Nonempty) (size : S.card = T.card - 1)
    (h : Join G S J F)
    (t : M → Triple I) (A : Finset M)
    (ok : ∀ m ∈ A, Eligible G S F (t m))
    (sep : ∀ m ∈ A, ∀ n ∈ A, m ≠ n → Disjoint (t m).support (t n).support) :
    ∃ X, X ⊆ S ∧ (∀ m ∈ A, Replaced (t m) X) ∧
      (∀ i, (∀ m ∈ A, i ∉ (t m).support) → (i ∈ X ↔ i ∈ F)) ∧
      (X ∪ J).card = T.card - 1 ∧
      ∀ B, Slides G B (X ∪ J) →
        Forest B (X ∪ J) ∧ internal B (X ∪ J) T ∧ spans B (X ∪ J) T := by
  obtain ⟨X,jX,all,kept⟩ := batch orig diff cover conn h t A ok sep
  have count := jX.size.trans size
  refine ⟨X,jX.old,all,kept,count,?_⟩
  intro B ch
  apply ch.tree nt _ count jX.acyclic
  intro i hi
  rcases Finset.mem_union.mp hi with hi|hi
  · exact en i (jX.old hi)
  exact ⟨sub (cover i hi).1,sub (cover i hi).2⟩
end ST
