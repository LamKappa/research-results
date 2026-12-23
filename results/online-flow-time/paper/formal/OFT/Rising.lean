module

public import OFT.Virtual
public import OFT.Fixed

/-! Increasing gap families, including independent scalings and
the endpoint class in which every list is a singleton. -/
@[expose] public section

noncomputable section
namespace OFT
open scoped ENNReal
universe u

def nearestPolicy : Policy := ⟨fun I => schedule I.toInstance (pull_sound nearest_sound I.name)⟩

theorem nearest_exec {ι : Type} [Fintype ι] (I : Input ι) :
    Executes I.toInstance (pull nearest I.name) (nearestPolicy.run I) := runs _ (pull_sound nearest_sound I.name)

theorem nearest_admissible {slot early : Bool} (F : MenuClass) :
    Admissible (lists slot early F) nearestPolicy := by
  constructor
  · intro ι ft I hi
    exact ((nearest_exec I).legal (slot:=slot) hi.1.grid).attempt
  · intro ι κ ft ft' I J hi hj t h
    have ea := nearest_exec I
    have eb := nearest_exec J
    exact uniform nearest_sound ea eb (named_nearest_stable _ _) (named_nearest_stable _ _)
      (Aligned.list_boards (early:=early) (slot:=slot) h ea.feasible eb.feasible hi.1 hj.1)

theorem nearest_serial (K : Problem) : nearestPolicy.Serial K :=
  fun I _ => (nearest_exec I).serial (named_nearest_stable _ _)

theorem Rising.prefix {g f : Gaps} (h : Rising g) (e : f <+: g) : Rising f :=
  List.Pairwise.sublist e.sublist h

theorem Rising.scale {g : Gaps} {a : ℝ} (h : Rising g) (ha : 0 < a) :
    Rising (OFT.scale a g) :=
  List.Pairwise.map _ (fun _ _ he => mul_le_mul_of_nonneg_left he ha.le) h

theorem rising_ratio {slot early : Bool} {F : MenuClass} {m : ℕ}
    (bounds : ∀ {ι : Type} (M : Menu ι), M.Valid slot → F M → ∀ i,
      (M.g i).length ≤ m ∧ Rising (M.g i)) :
    detCR (lists slot early F) ≤ ENNReal.ofReal (m:ℝ) := by
  refine (det_le (nearest_admissible F)).trans (worst_le (Nat.cast_nonneg _) ?_)
  intro ι ft I hi
  have hh := bounds I.plan hi.1.1 hi.2
  refine ⟨(nearest_exec I).feasible,?_⟩
  rw [opt_eq I.toInstance]
  exact virtual_bound (nearest_exec _) (srpt_feasible _)
    (fun i => (hi.1.2 i).length_le.trans (hh i).1)
    (fun i => (hh i).2.prefix (hi.1.2 i))

theorem fixed_rising {m : ℕ} {g : Gaps} (hm : g.length ≤ m) (hp : Rising g) (slot early : Bool) :
    detCR (fixed slot early g) ≤ ENNReal.ofReal (m:ℝ) := by
  refine rising_ratio ?_
  intro ι M _ he i;rw [he i];exact ⟨hm,hp⟩

theorem scaled_rising {m : ℕ} {g : Gaps} {ε : ℝ} (hm : g.length ≤ m) (hp : Rising g)
    (early : Bool) : detCR (scaledGame g ε early) ≤ ENNReal.ofReal (m:ℝ) := by
  refine rising_ratio ?_
  intro ι M _ he i
  obtain ⟨a,ha,_,hx⟩ := he.2 i
  rw [hx]
  exact ⟨by simpa [scale] using hm,hp.scale (zero_lt_one.trans_le ha)⟩

theorem endpoint {m : ℕ} {μ : ℝ} (hm : 1 ≤ m) (hμ : 1 ≤ μ)
    (hs : min (m:ℝ) μ = 1) (slot early common : Bool) :
    Exact.{u} (listProblem slot early common m μ) 1 := by
  refine exact_of (by rw [←hs];exact main_lower hm hμ slot early common) ?_
  suffices he : detCR (listProblem slot early common m μ) ≤ ENNReal.ofReal ((1:ℕ):ℝ) by
    simpa using he
  refine rising_ratio (m:=1) ?_
  intro ι M _ h i
  obtain ⟨t,ht⟩ := h.1 i
  have hnil : t.later = [] := by
    by_contra hn
    have h2 : 1 < m := (show 1 < (t.first::t.later).length by
      rw [List.length_cons];exact Nat.succ_lt_succ (List.length_pos_iff.mpr hn)).trans_le t.count
    have hp := (Positive.cons_iff.mp t.positive).1
    have hh := (Positive.cons_iff.mp t.positive).2.sum_pos hn
    have hb := t.span
    rw [List.sum_cons] at hb
    have hμ' : 1 < μ := by nlinarith
    exact hs.not_gt (lt_min (by exact_mod_cast h2) hμ')
  rw [ht,Table.gaps,hnil]
  exact ⟨le_rfl,List.pairwise_singleton ..⟩

end OFT
