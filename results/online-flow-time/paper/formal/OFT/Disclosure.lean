module

public import OFT.UnknownCount

/-! Simulation lower bound. On two realizations of a fixed table
family, common completion reports force common sequential disclosures.
No self-consistency assumption on the policy's own actions is used. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {I J : Input ι} {A B : Run ι}
  {t u : ℝ} {slot : Bool}

theorem common_right {P : ι → ℝ → Prop}
    (h : ∀ i, ∃ d : ℝ, u < d ∧ ∀ v, u ≤ v → v < d → P i v) :
    ∃ d : ℝ, u < d ∧ ∀ v, u ≤ v → v < d → ∀ i, P i v := by
  choose d hd he using h
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨u+1,by linarith,fun _ _ _ i => isEmptyElim i⟩
  | inr h' =>
    obtain ⟨i,_,hi⟩ := univ.exists_min_image d univ_nonempty
    exact ⟨d i,hd _,fun v hv hv' j => he j v hv (hv'.trans_le (hi _ (mem_univ _)))⟩

theorem constant_cursor (a : Feasible I.r I.p A) (i : ι) (hu : u < A.C i)
    {v : ℝ} (hv : u ≤ v)
    (hs : v < u + ((Cursor.current (I.g i) (A.y i u)).stop - A.y i u)) :
    Cursor.current (I.g i) (A.y i v) = Cursor.current (I.g i) (A.y i u) := by
  have he := Cursor.current_fits (I.pos i) (a.nn i u) ((live_eq a _ _).mp hu)
  exact (he.interior (a.mono i hv) (by linarith [a.speed i hv])).current_eq (I.pos i)

theorem signal_extension (a : Feasible I.r I.p A) (b : Feasible J.r J.p B)
    (hi : I.Listed slot) (hj : J.Listed slot) (pub : Published false I J t)
    (hf : SameFeedback A B t) (hu : u < t) (hx : ∀ i, A.y i u = B.y i u) :
    ∃ d : ℝ, u < d ∧ ∀ v, u ≤ v → v < d → ∀ i, v < t → opSignal I A v i = opSignal J B v i := by
  apply common_right
  intro i
  by_cases seen : I.r i < t ∨ J.r i < t
  case neg =>
    push Not at seen
    refine ⟨t,hu,?_⟩
    intro v _ hv _
    simp only [opSignal,ite_eq_right (hv.trans_le seen.1).not_ge,ite_eq_right (hv.trans_le seen.2).not_ge]
  obtain ⟨hr,hg⟩ := pub i (Or.inr seen)
  have hcur (ha : u < A.C i) :
      Cursor.current (I.g i) (A.y i u) = Cursor.current (J.g i) (B.y i u) := by
    have ha' := (Cursor.current_fits (I.pos i) (a.nn i u)
      ((live_eq a _ _).mp ha)).enlarge (hi.2 i)
    have hb' := (Cursor.current_fits (J.pos i) (b.nn i u)
      ((live_eq b _ _).mp ((hf.live hu i).mp ha))).enlarge (hj.2 i)
    rw [← hg,← hx] at hb'
    rw [←hx]
    exact ha'.unique (hi.1 i).2.1 hb'
  by_cases ha : u < A.C i
  · let d := u + ((Cursor.current (I.g i) (A.y i u)).stop-A.y i u)
    have hd : u < d := lt_add_of_pos_right _ (sub_pos.mpr
      (Cursor.current_fits (I.pos i) (a.nn i u) ((live_eq a _ _).mp ha)).hi)
    refine ⟨d,hd,?_⟩
    intro v hv he ht
    have he' : v < u + ((Cursor.current (J.g i) (B.y i u)).stop-B.y i u) := by
      unfold d at he
      rwa [hcur ha,hx i] at he
    have hh := (constant_cursor a i ha hv he).trans
      ((hcur ha).trans (constant_cursor b i ((hf.live hu i).mp ha) hv he').symm)
    rw [opSignal_eq I a.ends,opSignal_eq J b.ends]
    simp only [signal,hr,hh,hf.live ht i]
  · refine ⟨t,hu,?_⟩
    intro v hv he _
    have hn := not_lt.mpr ((le_of_not_gt ha).trans hv)
    rw [opSignal_eq I a.ends,opSignal_eq J b.ends]
    simp only [signal,hr,ite_eq_right hn,ite_eq_right (mt (hf.live he i).mpr hn)]

/-- A supremum argument synchronizes all disclosures up to t,
including simultaneous releases and operation endpoints. -/
theorem disclosure_until (a : Feasible I.r I.p A) (b : Feasible J.r J.p B)
    (hi : I.Listed slot) (hj : J.Listed slot) (pub : Published false I J t)
    (policy : ∀ u, u ≤ t → SameFeedback A B u →
      (∀ v, v < u → ∀ i, opSignal I A v i = opSignal J B v i) → ∀ i, A.y i u = B.y i u) :
    BlindUntil A B t := by
  intro w hwt hf
  have pub' : Published false I J w := by
    intro i he
    exact pub _ (he.imp_right (fun hh => hh.imp (fun z => z.trans_le hwt) (fun z => z.trans_le hwt)))
  rcases le_or_gt w 0 with hw|hw
  · exact fun i => (a.start i w (hw.trans (I.rn _))).trans
      (b.start i w (hw.trans (J.rn _))).symm
  let S := {s : ℝ | s ≤ w ∧ ∀ v, v < s → ∀ i, opSignal I A v i = opSignal J B v i}
  have h0 : 0 ∈ S := by
    refine ⟨hw.le,?_⟩
    intro v hv i
    exact (ite_eq_right (hv.trans_le (I.rn i)).not_ge).trans
      (ite_eq_right (hv.trans_le (J.rn i)).not_ge).symm
  have hs : S.Nonempty := ⟨_,h0⟩
  have hb : BddAbove S := ⟨w,fun s h => h.1⟩
  let q := sSup S
  have hq : q ≤ w := csSup_le hs (fun _ h => h.1)
  have hp : ∀ v, v < q → ∀ i, opSignal I A v i = opSignal J B v i := by
    intro v hv
    obtain ⟨z,hz,hvz⟩ := exists_lt_of_lt_csSup hs hv
    exact hz.2 _ hvz
  rcases hq.eq_or_lt with e|e
  · exact policy _ hwt hf (e ▸ hp)
  have he : SameFeedback A B q :=
    fun i hi => hf i (hi.imp (fun h => h.trans e) (fun h => h.trans e))
  obtain ⟨d,hd,he'⟩ := signal_extension a b hi hj pub' hf e (policy q (hq.trans hwt) he hp)
  have hm : min d w ∈ S := by
    refine ⟨min_le_right ..,?_⟩
    intro v hv i
    rcases lt_or_ge v q with hl|hl
    · exact hp _ hl _
    · exact he' v hl (lt_min_iff.mp hv).1 i (lt_min_iff.mp hv).2
  exact False.elim ((lt_min hd e).not_ge (le_csSup hb hm))

theorem disclosure_blind (a : Feasible I.r I.p A) (b : Feasible J.r J.p B)
    (hi : I.Listed slot) (hj : J.Listed slot) (hr : I.r = J.r) (hg : I.table = J.table)
    (policy : ∀ u, SameFeedback A B u →
      (∀ v, v < u → ∀ i, opSignal I A v i = opSignal J B v i) → ∀ i, A.y i u = B.y i u)
    (t : ℝ) : BlindUntil A B t :=
  disclosure_until a b hi hj (fun i _ => ⟨congrFun hr i,congrFun hg i⟩) (fun u _ => policy u)

end OFT
