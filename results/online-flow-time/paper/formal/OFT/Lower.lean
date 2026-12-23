module

public import OFT.Force

/-! The one-list lower bound. We use a strict test C below a term of
the finite maximum L, so taking a supremum requires no attained limit. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset

def LTerm (g : Gaps) (L : ℝ) : Prop := L = 1 ∨
  ∃ u : Gaps, ∃ d : ℝ, ∃ z : Gaps, u ≠ [] ∧ g = (u++[d])++z ∧ L = lastRatio u d

theorem force_scales {C L : ℝ} {g : Gaps} (pg : Positive g) (hL : LTerm g L)
    (hc : 1 ≤ C) (h : C < L) :
    ∃ b : ℝ, 1 < b ∧ ∃ n M : ℕ, 0 < n ∧ 0 < M ∧
    ∀ (slot : Bool) (σ : Fin n ⊕ Fin M → ℝ), (∀ i, 1 ≤ σ i ∧ σ i ≤ b) →
      (slot = true → ∀ i, Integral (scale (σ i) g)) →
      ∃ I : Menu (Fin n ⊕ Fin M), I.Valid slot ∧
        (∀ i, I.g i = scale (σ i) g) ∧ I.Clears ∧ I.Hard slot C := by
  rcases hL with e|⟨u,d,z,hu,rfl,rfl⟩
  · linarith
  cases u with
  | nil => contradiction
  | cons a u =>
    let v := a::u
    let w := v++[d]
    let D := MaxGap v
    let ξ := max (d-D) 0
    have pw : Positive w := pg.of_append
    have pv : Positive v := pw.of_append
    have ha := (Positive.cons_iff.mp pv).1
    have hd := pw d (List.mem_append_right _ (by simp))
    have hD : a ≤ D := le_max_left ..
    have hDp := ha.trans_le hD
    have hc' : 0 ≤ C := by linarith
    have hit : Entry w a := Entry.first
    have he : w.sum-ξ = v.sum + min d D := by
      simp only [w,List.sum_append,List.sum_singleton,ξ]
      rw [min_def,max_def];split_ifs <;> linarith
    have hcd : C*D < w.sum-ξ := by rw [he]; exact (lt_div_iff₀ hDp).mp h
    have hξ : ξ ≤ w.sum := by linarith [mul_nonneg hc' hDp.le]
    obtain ⟨H,q,b,hH,hq,hq',hqH,hb,hbH⟩ := chooseRates hc' hDp hcd
    obtain ⟨P,hr⟩ := Draw.geometric (d:=d) v pv hd (le_refl D) hq hq' hqH hH.le
    have hp : 0 < P.π := P.atom
    obtain ⟨n,M,hn,hM,hgap⟩ := chooseTrain hc' (mul_pos (by linarith : 0 < b) (hDp.trans hH))
      hbH hp (mul_nonneg (by linarith : 0 ≤ b) pw.sum_nonneg) ha
    refine ⟨b,hb,n,M,hn,hM,?_⟩
    intro slot σ hs hi
    apply P.force z hc' hb ha (hD.trans hH.le) pw pg hit
      (fun x hx => hx.bounds pw) hr hξ _ σ hs hi
    simpa only [Fintype.card_fin] using hgap

def single (a : ℝ) : Run Unit := ⟨fun _ => piece 0 a,fun _ => a⟩

theorem single_valid {a : ℝ} (ha : 0 < a) :
    Feasible (fun _ => 0) (fun _ => a) (single a) := by
  refine ⟨fun _ => le_rfl,fun _ => ha,fun _ _ h => piece.start ha.le h,
    fun _ => piece.mono _ _,fun _ _ => piece.le,?_,?_⟩
  · intro s t h
    simpa [single] using piece.speed 0 a h
  · intro i t
    simpa [single] using piece.hits (s:=0) (t:=t) ha

theorem single_hard {a C : ℝ} {z : Gaps} {slot : Bool} (pg : Positive (a::z))
    (hi : slot = true → Integral (a::z)) (h : C < 1) :
    ∃ I : Menu Unit, I.Valid slot ∧ I.Common (a::z) ∧ I.Clears ∧ I.Hard slot C := by
  let I : Menu Unit := ⟨fun _ => 0,fun _ => a::z⟩
  have ha := (Positive.cons_iff.mp pg).1
  refine ⟨I,fun i => ⟨le_rfl,pg,List.cons_ne_nil _ _,fun he => ⟨NatTime.zero,hi he⟩⟩,
    fun i => rfl,fun n _ i => by change NatTime ((n:ℝ)*0);simp,?_⟩
  refine I.from_law (d:=a) Law.unit (fun _ _ => a) (fun _ => single a)
    (fun _ _ => Entry.first) (fun _ => ⟨single_valid ha,?_⟩) ?_ ?_
  · intro he
    have hn : NatTime a := hi he _ (by simp)
    exact (single_valid ha).slots fun _ _ ht => piece.natural NatTime.zero hn ht
  · simpa [Run.flow,single,I] using mul_lt_mul_of_pos_right h ha
  · intro A hA _
    rw [Law.unit_E]
    simpa [Run.flow] using (hA ()).cost_lb ()

/-- One announced list, even for integer slots with a fixed integral list. -/
theorem common_lower {C L : ℝ} {g : Gaps} {slot : Bool}
    (pg : Positive g) (ng : g ≠ []) (hi : slot = true → Integral g)
    (hL : LTerm g L) (h : C < L) :
    ∃ ι : Type, ∃ _ : Fintype ι, ∃ I : Menu ι,
      I.Valid slot ∧ I.Common g ∧ I.Hard slot C := by
  rcases lt_or_ge C 1 with hc|hc
  · cases g with
    | nil => contradiction
    | cons a z =>
      obtain ⟨I,hv,he,_,hh⟩ := single_hard pg hi hc
      exact ⟨Unit,inferInstance,I,hv,he,hh⟩
  obtain ⟨b,hb,n,M,_,_,force⟩ := force_scales pg hL hc h
  obtain ⟨I,hv,hs,_,hd⟩ := force slot (fun _ => 1) (fun _ => ⟨le_rfl,hb.le⟩)
    (fun he _ => by simpa using hi he)
  exact ⟨_,inferInstance,I,hv,fun i => (hs i).trans (scale_one _),hd⟩

end OFT
