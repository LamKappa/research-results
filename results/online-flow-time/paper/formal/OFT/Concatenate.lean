module

public import OFT.Trial
public import OFT.Layout

/-! A finite induction on the given number of rounds. The input used
by each simulation has exactly 3q + M jobs. Unspecified offers are
placed at or beyond the current horizon. -/
@[expose] public section

noncomputable section
namespace OFT.Pair
open Finset Role
open scoped Classical

variable {q M : ℕ}

def defaultRound : Round :=
  ⟨⟨131,103,49,true,⟨131,by norm_num⟩,⟨103,by norm_num⟩,⟨49,by norm_num⟩,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num [Xsize]⟩,false,false⟩

namespace Layout
variable (L : Layout q) {i j : Fin q} {b : Round} (P : Agent (Jobs q M))

def Holds (P : Agent (Jobs q M)) (i : Fin q) : Prop :=
  ∀ x : Role, power i/2 ≤ (L.job i x).p - (P.run (L.data M)).y (.inl (i,x)) (L.cutoff i)

def set (i : Fin q) (b : Round) : Layout q :=
  ⟨Function.update L.rounds i b⟩

@[simp] theorem set_here (i : Fin q) (b : Round) : (L.set i b).rounds i = b := by simp [set]
theorem set_other (b : Round) (h : j < i) : (L.set i b).rounds j = L.rounds j := by
  simp only [set,Function.update_of_ne h.ne]

theorem set_start (b : Round) (h : j ≤ i) : (L.set i b).beginAt j = L.beginAt j := by
  unfold beginAt prior
  refine sum_congr rfl (fun k hk => ?_)
  rw [length,length,L.set_other b ((mem_filter.mp hk).2.trans_le h)]

theorem set_cut (b : Round) (h : j < i) : (L.set i b).cutoff j = L.cutoff j := by
  rw [cutoff,cutoff,L.set_start _ h.le,length,length,L.set_other b h]

theorem set_zoom (b : Round) (h : j ≤ i) : (L.set i b).zoom j = L.zoom j := by
  unfold zoom
  congr 1
  exact L.set_start _ h

theorem set_job (b : Round) (h : j < i) (x : Role) : (L.set i b).job j x = L.job j x := by
  rw [job,job,L.set_zoom _ h.le,L.set_other b h]

theorem hidden (i : Fin q) (k : Fin q) (x : Role) (h : i ≤ k) :
    L.beginAt i ≤ (L.job k x).r := by
  rcases h.eq_or_lt with rfl|he
  · exact (L.job_release _ x).1
  · exact ((L.start_lt i).le.trans (L.ordered he)).trans (L.job_release k x).1

theorem preserve (b : Round) (h : j < i) (ok : L.Holds P j) :
    (L.set i b).Holds P j := by
  intro x
  have he : L.cutoff j ≤ (L.set i b).beginAt i := by
    rw [L.set_start _ le_rfl];exact L.ordered h
  have same : ∀ k, (P.run (L.data M)).y k (L.cutoff j) =
      (P.run ((L.set i b).data M)).y k (L.cutoff j) := by
    apply P.replay
    rintro (⟨l,z⟩|l)
    · rw [data_old,data_old]
      rcases lt_or_ge l i with hl|hl
      · exact Or.inl (L.set_job b hl z).symm
      · exact Or.inr (Or.inr ⟨(L.ordered h).trans (L.hidden _ _ _ hl),
          he.trans ((L.set i b).hidden _ _ _ hl)⟩)
    · exact Or.inr (Or.inr ⟨(L.cut_le j).trans (L.train_le l),
        he.trans (((L.set i b).start_lt i).le.trans
          (((L.set i b).cut_le i).trans ((L.set i b).train_le l)))⟩)
  rw [L.set_cut b h,L.set_job b h,←same]
  exact ok x

def trialScene (M : ℕ) (i : Fin q) : Scene (Jobs q M) where
  toZoom := L.zoom i
  key := label M i
  rest j := match j with
    | .inl (k,x) => if k < i then L.job k x else
        Offer.unit ((L.zoom i).time 400) ((L.zoom i).natural ⟨400,by norm_num⟩)
    | .inr _ => Offer.unit ((L.zoom i).time 400) ((L.zoom i).natural ⟨400,by norm_num⟩)

theorem set_end (i : Fin q) (b : Round) :
    (L.set i b).cutoff i = (L.zoom i).time b.dur := by
  rw [cutoff,length,L.set_start _ le_rfl,L.set_here];rfl

theorem round_agrees (i : Fin q) (b : Round) (k : Jobs q M) :
    let D := (L.trialScene M i).patch b.offer
    let E := (L.set i b).data M
    let t := (L.set i b).cutoff i
    D k = E k ∨ (t ≤ (D k).r ∧ t ≤ (E k).r) := by
  let F := L.trialScene M i
  have hf : (L.set i b).cutoff i ≤ (L.zoom i).time 400 := by
    rw [L.set_end]; exact (L.zoom i).mono (b.duration.2.trans (by norm_num))
  dsimp only
  rcases k with ⟨j,x⟩ | j
  · rw [data_old]
    by_cases he : j = i
    · subst j
      left
      change F.patch b.offer (F.key x) = _
      rw [F.at_key,job,L.set_zoom _ le_rfl,L.set_here];rfl
    have hoff : ∀ y, F.key y ≠ Sum.inl (j,x) := by
      intro y h
      exact he (Prod.mk.inj (Sum.inl.inj h)).1.symm
    rw [F.off_key _ hoff]
    rcases lt_or_gt_of_ne he with h|h
    · left;rw [L.set_job _ h];simp [F,trialScene,h]
    · right
      refine ⟨?_,((L.set i b).ordered h).trans ((L.set i b).job_release j x).1⟩
      simpa [F,trialScene,h.not_gt,Offer.unit] using hf
  · have hoff : ∀ y, F.key y ≠ Sum.inr j := by intro y;simp [F,trialScene,label]
    rw [F.off_key _ hoff]
    exact Or.inr ⟨hf,((L.set i b).cut_le i).trans ((L.set i b).train_le _)⟩

theorem add_one (i : Fin q) : ∃ b, (L.set i b).Holds P i := by
  let F := L.trialScene M i
  obtain ⟨b,hb⟩ := F.force_round P
  have same : ∀ k, (P.run (F.patch b.offer)).y k ((L.set i b).cutoff i) =
      (P.run ((L.set i b).data M)).y k ((L.set i b).cutoff i) := by
    exact P.replay fun k => (L.round_agrees i b k).imp_right Or.inr
  refine ⟨b,fun x => ?_⟩
  rw [←same,L.set_end,job,L.set_zoom _ le_rfl,L.set_here]
  exact hb x

theorem assemble (k : ℕ) (hk : k ≤ q) :
    ∃ D : Layout q, ∀ i : Fin q, i.val < k → D.Holds P i := by
  induction k with
  | zero => exact ⟨⟨fun _ => defaultRound⟩,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    obtain ⟨D,hd⟩ := ih (by omega)
    let i : Fin q := ⟨k,hk⟩
    obtain ⟨b,hb⟩ := D.add_one P i
    refine ⟨D.set i b,?_⟩
    intro j hj
    have he : j ≤ i := Nat.le_of_lt_succ hj
    rcases he.eq_or_lt with h|h
    · rwa [h]
    · exact D.preserve P b h (hd _ h)

theorem force_all : ∃ D : Layout q, ∀ i, D.Holds P i := by
  obtain ⟨D,h⟩ := assemble P q le_rfl
  exact ⟨D,fun i => h _ i.isLt⟩

theorem retained (hh : ∀ i, L.Holds P i) (j : Fin q × Role) :
    1 < (L.data M (.inl j)).p - (P.run (L.data M)).y (.inl j) L.T := by
  have he := (P.good (L.data M)).speed (.inl j) (L.cut_le j.1)
  change 1 < (L.job j.1 j.2).p - _
  linarith [hh j.1 j.2,L.remaining j.1,power_lb j.1]

end Layout
end OFT.Pair
