module

public import OFT.Machine

/-! A full step ends at a release or at the end of the operation in
service. This decreases the number of unseen releases and unpassed
positive operation ends, including when several events coincide. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
variable {ι : Type} [Fintype ι] {I : Instance ι} {s : State ι}
  {R : Rule ι} {a : Option ι} {u : ℝ}

def State.Grid (s : State ι) := NatTime s.t ∧ ∀ i, NatTime (s.x i)

namespace Instance

def Edge (I : Instance ι) (s : State ι) (a : Option ι) (u : ℝ) :=
  (∃ i, s.t < I.r i ∧ u = I.r i) ∨
  (∃ i, a = some i ∧ (s.next a u).x i = ((I.board s).op i).stop)

def future (I : Instance ι) (s : State ι) := univ.filter (fun i => s.t < I.r i)

def ends (I : Instance ι) (s : State ι) (i : ι) :=
  (I.g i).inits.toFinset.filter (fun v => s.x i < v.sum)

def fuel (I : Instance ι) (s : State ι) :=
  (I.future s).card + ∑ i, (I.ends s i).card

theorem Step.decrease (h : I.Step s a u) (e : I.Edge s a u) :
    I.fuel (s.next a u) < I.fuel s := by
  have hf : I.future (s.next a u) ⊆ I.future s := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,h.lt.trans (mem_filter.mp hi).2⟩
  have he (i : ι) : I.ends (s.next a u) i ⊆ I.ends s i := by
    intro v hv
    obtain ⟨hv,ht⟩ := mem_filter.mp hv
    have hx : s.x i ≤ (s.next a u).x i :=
      le_add_of_nonneg_right (inc_nn _ _ (sub_nonneg.mpr h.lt.le))
    exact mem_filter.mpr ⟨hv,hx.trans_lt ht⟩
  unfold fuel
  rcases e with ⟨i,hi,rfl⟩ | ⟨i,hi,hu⟩
  · have hs : I.future (s.next a (I.r i)) ⊂ I.future s := by
      refine ⟨hf,fun h' => ?_⟩
      have hh := h' (show i ∈ I.future s from mem_filter.mpr ⟨mem_univ _,hi⟩)
      exact lt_irrefl (I.r i) (mem_filter.mp hh).2
    exact Nat.add_lt_add_of_lt_of_le (card_lt_card hs)
      (sum_le_sum fun j _ => card_le_card (he j))
  · have hs : I.ends (s.next a u) i ⊂ I.ends s i := by
      have hi' := h.ok.fit (h.active hi)
      have hm : ((I.board s).op i).seen ∈ I.ends s i := by
        exact mem_filter.mpr ⟨List.mem_toFinset.mpr ((List.mem_inits _ _).mpr hi'.exposed),hi'.hi⟩
      exact ⟨he i,fun h' => (mem_filter.mp (h' hm)).2.ne hu⟩
    exact Nat.add_lt_add_of_le_of_lt (card_le_card hf)
      (sum_lt_sum (fun j _ => card_le_card (he j)) ⟨i,mem_univ _,card_lt_card hs⟩)

theorem Step.grid (h : I.Step s a u) (e : I.Edge s a u) (hg : I.Grid) (hs : s.Grid) :
    (s.next a u).Grid := by
  have hu : NatTime u := by
    rcases e with ⟨i,_,rfl⟩|⟨i,hi,he⟩
    · exact (hg i).1
    have hf := h.ok.fit (h.active hi)
    have hn : NatTime ((I.board s).op i).stop :=
      Integral.sum fun z hz => (hg i).2 _ (hf.exposed.subset hz)
    simp only [State.next,inc_hit hi] at he
    have hd : NatTime (u-s.t) := by
      have hh := hn.sub (hs.2 i) hf.hi.le
      rw [←he,add_sub_cancel_left] at hh
      exact hh
    simpa using hs.1.add hd
  refine ⟨hu,?_⟩
  intro i
  by_cases hi : a = some i
  · simp only [State.next,inc_hit hi]
    exact (hs.2 i).add (hu.sub hs.1 h.lt.le)
  · simp only [State.next,inc_miss hi,add_zero]
    exact hs.2 i

theorem next_event (hs : I.OK s) (ha : R.Sound) (hd : ¬ I.Done s) :
    ∃ u : ℝ, I.Step s (R (I.board s)) u ∧ I.Edge s (R (I.board s)) u := by
  let b := I.board s
  have hr : ∀ i, i ∈ I.future s ↔ s.t < I.r i := by simp [future]
  cases ht : R (I.board s) with
  | none =>
    have he : I.live s = ∅ := (ha b).1 ht
    have hn : (I.future s).Nonempty := by
      unfold Done at hd
      push Not at hd
      obtain ⟨i,hi⟩ := hd
      refine ⟨i,(hr i).mpr (lt_of_not_ge ?_)⟩
      intro h
      have hm : i ∈ I.live s := mem_live.mpr ⟨h,lt_of_le_of_ne (hs.le i) hi⟩
      simp [he] at hm
    obtain ⟨j,hj,hmin⟩ := (I.future s).exists_min_image I.r hn
    exact ⟨I.r j,⟨hs,(hr j).mp hj,fun i h => hmin i ((hr i).mpr h),
      fun _ => he,by simp⟩,Or.inl ⟨j,(hr j).mp hj,rfl⟩⟩
  | some i =>
    have hi : i ∈ I.live s := (ha b).2 i ht
    let t := s.t + (((I.board s).op i).stop - s.x i)
    have hlt : s.t < t := lt_add_of_pos_right _ (sub_pos.mpr (hs.fit hi).hi)
    have step {v : ℝ} (hv : s.t < v) (hv' : v ≤ t) (h : ∀ j, s.t < I.r j → v ≤ I.r j) :
        I.Step s (some i) v := by
      refine ⟨hs,hv,h,by simp,?_⟩
      rintro j e
      obtain rfl := Option.some.inj e
      exact ⟨hi,by unfold t at hv';linarith⟩
    by_cases h : ∀ j, s.t < I.r j → t ≤ I.r j
    · refine ⟨t,step hlt le_rfl h,Or.inr ⟨i,rfl,?_⟩⟩
      simp only [State.next,inc_same,t]
      ring
    push Not at h
    obtain ⟨j,hj,hjt⟩ := h
    have hm := (hr j).mpr hj
    obtain ⟨k,hk,hmin⟩ := (I.future s).exists_min_image I.r ⟨j,hm⟩
    exact ⟨I.r k,step ((hr k).mp hk) ((hmin _ hm).trans hjt.le)
      (fun i e => hmin _ ((hr i).mpr e)),Or.inl ⟨k,(hr k).mp hk,rfl⟩⟩

end Instance
end OFT
