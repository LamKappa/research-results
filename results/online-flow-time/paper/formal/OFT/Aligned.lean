module

public import OFT.Information
public import OFT.NamedStack

/-! A revealed prefix is compared by job ID, with no bijection
required between the unreleased parts of the two input universes. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical
variable {ι κ : Type} {I : Input ι} {J : Input κ} {A : Run ι} {B : Run κ}
  {t v : ℝ} {kind : Info} {i : ι} {j : κ}

theorem MatchJob.live (h : MatchJob kind I J A B t i j)
    (a : A.ends) (b : B.ends) (hv : v < t) : v < A.C i ↔ v < B.C j := by
  constructor
  · intro he;by_contra! hn
    rw [h.done (Or.inr ⟨b _,hn.trans_lt hv⟩)] at he
    exact he.not_ge hn
  · intro he;by_contra! hn
    rw [←h.done (Or.inl ⟨a _,hn.trans_lt hv⟩)] at he
    exact he.not_ge hn

theorem Aligned.identify (h : Aligned kind I J A B t)
    (hi : I.r i < t) (hn : I.name i = J.name j) : MatchJob kind I J A B t i j := by
  obtain ⟨j',he⟩ := h.forth i (Or.inr hi)
  exact (J.name.injective (he.name.symm.trans hn)) ▸ he

variable [Fintype ι] [Fintype κ]

theorem Aligned.jobs (h : Aligned kind I J A B t)
    (a : A.ends) (b : B.ends) (hv : v < t) :
    (A.jobs I.r v).map I.name = (B.jobs J.r v).map J.name := by
  ext n
  rw [mem_map,mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨hi,hc⟩ := Run.mem_jobs.mp hi
    obtain ⟨j,e⟩ := h.forth i (Or.inr (hi.trans_lt hv))
    exact ⟨j,Run.mem_jobs.mpr ⟨e.release.ge.trans hi,(e.live a b hv).mp hc⟩,e.name.symm⟩
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨hj,hc⟩ := Run.mem_jobs.mp hj
    obtain ⟨i,e⟩ := h.back j (Or.inr (hj.trans_lt hv))
    exact ⟨i,Run.mem_jobs.mpr ⟨e.release.le.trans hj,(e.live a b hv).mpr hc⟩,e.name⟩

theorem Aligned.operation_boards {est : Bool} (h : Aligned (.operations est) I J A B t)
    (a : Feasible I.r I.p A) (b : Feasible J.r J.p B) :
    MatchBoards I.toInstance J.toInstance I.name J.name A B t := by
  refine match_live a b ?_
  intro v _ hv _
  refine ⟨h.jobs a.ends b.ends hv,?_⟩
  intro i hi j hj hn
  obtain ⟨hi,hci⟩ := Run.mem_jobs.mp hi
  obtain ⟨hj,hcj⟩ := Run.mem_jobs.mp hj
  have he := h.identify (hi.trans_lt hv) hn
  have hh := he.data.2 _ hv
  simp only [opSignal,ite_eq_left hi,ite_eq_left hj,hci,hcj,or_true,ite_true,
    Option.some.injEq,Prod.mk.injEq] at hh
  exact hh

def namedRun (I : Instance ι) (f : ι ↪ ℕ) (β : ℕ) :=
  schedule I (pull_sound (dispatch β).sound f)

theorem named_exec (I : Instance ι) (f : ι ↪ ℕ) (β : ℕ) :
    Executes I (pull (stackRule β) f) (namedRun I f β) := runs _ _

theorem named_bound (I : Instance ι) (f : ι ↪ ℕ) {L : ℝ} (hn : 0 ≤ L)
    (hp : ∀ i, PrefixBound (I.g i) L) (b : Feasible I.r I.p A) :
    (namedRun I f 2).flow I.r ≤ 24*(1+L)*A.flow I.r := by
  have h := (named_exec I f 2).upper b hn (fun i => (hp i).allow hn)
    (named_dispatch (dispatch 2) f) le_rfl
  convert h using 1
  push_cast;ring

end OFT
