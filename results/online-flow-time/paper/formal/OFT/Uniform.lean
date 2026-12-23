module

public import OFT.Names

/-! If the observed job IDs and their fields coincide up to time t,
the two service vectors agree at t on every common ID, regardless of
the two cardinalities. The name space is always ℕ. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {I : Instance ι} {J : Instance κ} {f : ι ↪ ℕ} {g : κ ↪ ℕ}
  {A : Run ι} {B : Run κ} {R : Rule ℕ} {t : ℝ}

def MatchY (f : ι ↪ ℕ) (g : κ ↪ ℕ) (A : Run ι) (B : Run κ) (t : ℝ) :=
  ∀ i j, f i = g j → A.y i t = B.y j t

def MatchBoards (I : Instance ι) (J : Instance κ) (f : ι ↪ ℕ) (g : κ ↪ ℕ)
    (A : Run ι) (B : Run κ) (t : ℝ) :=
  ∀ v, 0 ≤ v → v < t → MatchY f g A B v →
    (I.board (atTime A.y v)).named f = (J.board (atTime B.y v)).named g

theorem uniform (hr : R.Sound) (ea : Executes I (pull R f) A) (eb : Executes J (pull R g) B)
    (sa : Stable I (pull R f)) (sb : Stable J (pull R g))
    (h : MatchBoards I J f g A B t) :
    MatchY f g A B t := by
  rcases le_or_gt t 0 with ht|ht
  · exact fun i j _ => (ea.feasible.start i _ (ht.trans (I.rn i))).trans
      (eb.feasible.start j _ (ht.trans (J.rn j))).symm
  let S := {v : ℝ | 0 ≤ v ∧ v ≤ t ∧ MatchY f g A B v}
  have h0 : 0 ∈ S :=
    ⟨le_rfl,ht.le,fun i j _ => (ea.feasible.init i).trans (eb.feasible.init j).symm⟩
  have hs : S.Nonempty := ⟨0,h0⟩
  have hb : BddAbove S := ⟨t,fun _ h => h.2.1⟩
  let w := sSup S
  have hw : 0 ≤ w := le_csSup hb h0
  have hwt : w ≤ t := csSup_le hs (fun _ h => h.2.1)
  have eq : MatchY f g A B w := by
    intro i j hij
    by_contra he
    have hp := abs_pos.mpr (sub_ne_zero.mpr he)
    obtain ⟨v,hv,he'⟩ := exists_lt_of_lt_csSup hs (sub_lt_self w hp)
    have hvw : v ≤ w := le_csSup hb hv
    have h1 := ea.feasible.speed i hvw
    have h2 := eb.feasible.speed j hvw
    have h3 := ea.feasible.mono i hvw
    have h4 := eb.feasible.mono j hvw
    have h5 := hv.2.2 i j hij
    rw [abs_eq_max_neg] at he'
    rcases max_choice (A.y i w - B.y j w) (-(A.y i w - B.y j w)) with e|e <;>
      rw [e] at he' <;> linarith
  rcases hwt.eq_or_lt with e|e
  · rwa [←e]
  obtain ⟨u,hu,hu'⟩ := ea.follows sa w hw
  obtain ⟨v,hv,hv'⟩ := eb.follows sb w hw
  let z := min t (min u v)
  have hz : w < z := lt_min e (lt_min hu hv)
  have hm : z ∈ S := by
    refine ⟨hw.trans hz.le,min_le_left ..,?_⟩
    intro i j hij
    rw [hu' i z hz.le ((min_le_right ..).trans (min_le_left ..)),
      hv' j z hz.le ((min_le_right ..).trans (min_le_right ..)),
      pull_inc hr (h w hw e eq) hij,eq _ _ hij]
  exact False.elim (hz.not_ge (le_csSup hb hm))

/-- It suffices to match live names, release times and the disclosed
current cursors at a common service vector. -/
theorem match_live (a : Feasible I.r I.p A) (b : Feasible J.r J.p B)
    (h : ∀ v, 0 ≤ v → v < t → MatchY f g A B v →
      (A.jobs I.r v).map f = (B.jobs J.r v).map g ∧
      ∀ i ∈ A.jobs I.r v, ∀ j ∈ B.jobs J.r v, f i = g j →
        I.r i = J.r j ∧ Cursor.current (I.g i) (A.y i v) =
          Cursor.current (J.g j) (B.y j v)) : MatchBoards I J f g A B t := by
  intro v hv ht e
  obtain ⟨hm,he⟩ := h v hv ht e
  rw [Instance.jobs_eq a,Instance.jobs_eq b] at hm he
  refine Board.named_eq hm ?_
  intro i hi j hj hij
  rw [Instance.op_at hi,Instance.op_at hj,Instance.x_at hi,Instance.x_at hj,Instance.r_at hi,
    Instance.r_at hj]
  exact ⟨(he _ hi _ hj hij).2,e _ _ hij,(he _ hi _ hj hij).1⟩

end OFT
