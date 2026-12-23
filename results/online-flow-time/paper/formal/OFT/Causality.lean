module

public import OFT.Execute

/-! External histories contain releases, the sequence of operation
lengths disclosed so far, and completion status. They contain no
service counters and no past choices. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset

variable {ι : Type} [Fintype ι] {I J : Instance ι} {R : Rule ι} {A B : Run ι}
  {t : ℝ}

def signal (I : Instance ι) (A : Run ι) (v : ℝ) (i : ι) : Option (ℝ × Option Cursor) :=
  if I.r i ≤ v then
    some (I.r i, if v < A.C i then some (Cursor.current (I.g i) (A.y i v)) else none)
  else none

def SameSignals (I J : Instance ι) (A B : Run ι) (t : ℝ) :=
  ∀ v, v < t → ∀ i, signal I A v i = signal J B v i

/-- The information needed at a common service vector. Equality is
required only before t. The vector itself is then determined by the rule. -/
def BoardsAgree (I J : Instance ι) (A B : Run ι) (t : ℝ) :=
  ∀ v, 0 ≤ v → v < t → (∀ i, A.y i v = B.y i v) →
    I.board (atTime A.y v) = J.board (atTime B.y v)

theorem board_eq_of (ha : Feasible I.r I.p A) (hb : Feasible J.r J.p B) {v : ℝ}
    (hx : ∀ i, A.y i v = B.y i v)
    (hv : ∀ i, (I.r i ≤ v ∧ v < A.C i) ↔ (J.r i ≤ v ∧ v < B.C i))
    (he : ∀ i, I.r i ≤ v → v < A.C i → I.r i = J.r i ∧
      Cursor.current (I.g i) (A.y i v) = Cursor.current (J.g i) (B.y i v)) :
    I.board (atTime A.y v) = J.board (atTime B.y v) := by
  classical
  have hl : I.live (atTime A.y v) = J.live (atTime B.y v) := by
    rw [←Instance.jobs_eq ha,←Instance.jobs_eq hb];ext i
    simp only [Run.mem_jobs]; exact hv i
  have hm (i : ι) (h : i ∈ J.live (atTime B.y v)) : I.r i ≤ v ∧ v < A.C i := by
    rw [←hl,←Instance.jobs_eq ha] at h;exact Run.mem_jobs.mp h
  simp only [Instance.board,hl]
  congr 1
  · funext i
    by_cases e : i ∈ J.live (atTime B.y v)
    · exact if_congr (Iff.rfl) (he i (hm i e).1 (hm i e).2).2 rfl
    · simp only [ite_eq_right e]
  · funext i;exact if_congr Iff.rfl (hx i) rfl
  · funext i
    by_cases e : i ∈ J.live (atTime B.y v)
    · exact if_congr Iff.rfl (he i (hm i e).1 (hm i e).2).1 rfl
    · simp only [ite_eq_right e]

theorem SameSignals.boards (hs : SameSignals I J A B t)
    (ha : Feasible I.r I.p A) (hb : Feasible J.r J.p B) : BoardsAgree I J A B t := by
  intro v _ hv hx
  refine board_eq_of ha hb hx ?_ ?_
  · intro i
    have he := hs v hv i
    unfold signal at he
    split_ifs at he <;> grind
  · intro i h h'
    have he := hs v hv i
    unfold signal at he
    rw [ite_eq_left h,ite_eq_left h'] at he
    split_ifs at he <;> simp_all

theorem same_service (ea : Executes I R A) (eb : Executes J R B)
    (sa : Stable I R) (sb : Stable J R) (h : BoardsAgree I J A B t) :
    ∀ i, A.y i t = B.y i t := by
  rcases le_or_gt t 0 with ht|ht
  · exact fun i => (ea.feasible.start i _ (ht.trans (I.rn i))).trans
      (eb.feasible.start i _ (ht.trans (J.rn i))).symm
  let S := {v : ℝ | 0 ≤ v ∧ v ≤ t ∧ ∀ i, A.y i v = B.y i v}
  have h0 : 0 ∈ S :=
    ⟨le_rfl,ht.le,fun i => (ea.feasible.init i).trans (eb.feasible.init i).symm⟩
  have hs : S.Nonempty := ⟨0,h0⟩
  have hb : BddAbove S := ⟨t,fun _ h => h.2.1⟩
  let w := sSup S
  have hw : 0 ≤ w := le_csSup hb h0
  have hwt : w ≤ t := csSup_le hs (fun _ h => h.2.1)
  have eq (i : ι) : A.y i w = B.y i w := by
    by_contra he
    have hp := abs_pos.mpr (sub_ne_zero.mpr he)
    obtain ⟨v,hv,he'⟩ := exists_lt_of_lt_csSup hs (sub_lt_self w hp)
    have hvw : v ≤ w := le_csSup hb hv
    have h1 := ea.feasible.speed i hvw
    have h2 := eb.feasible.speed i hvw
    have h3 := ea.feasible.mono i hvw
    have h4 := eb.feasible.mono i hvw
    have h5 := hv.2.2 i
    rw [abs_eq_max_neg] at he'
    rcases max_choice (A.y i w - B.y i w) (-(A.y i w - B.y i w)) with e|e <;>
      rw [e] at he' <;> linarith
  rcases hwt.eq_or_lt with e|e
  · rwa [←e]
  obtain ⟨u,hu,hu'⟩ := ea.follows sa w hw
  obtain ⟨v,hv,hv'⟩ := eb.follows sb w hw
  let z := min t (min u v)
  have hz : w < z := lt_min e (lt_min hu hv)
  have hm : z ∈ S := by
    refine ⟨hw.trans hz.le,min_le_left ..,?_⟩
    intro i
    rw [hu' i z hz.le ((min_le_right ..).trans (min_le_left ..)),
      hv' i z hz.le ((min_le_right ..).trans (min_le_right ..)),h w hw e eq,eq]
  exact False.elim (hz.not_ge (le_csSup hb hm))

theorem causal (ea : Executes I R A) (eb : Executes J R B)
    (sa : Stable I R) (sb : Stable J R) (h : SameSignals I J A B t) :
    ∀ i, A.y i t = B.y i t :=
  same_service ea eb sa sb (h.boards ea.feasible eb.feasible)

end OFT
