module

public import OFT.Ratio
public import OFT.Aligned
public import OFT.Sequential
public import OFT.Disjoint

/-! A list can hide a realized positive prefix. The current operation
of a live job is determined by the full list and the service already
provided, without the length of that realized prefix. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical ENNReal

variable {ι : Type} {I J : Input ι} {A B : Run ι} {early slot : Bool}

def Input.plan (I : Input ι) : Menu ι := ⟨I.r,I.table⟩

def Input.Listed (I : Input ι) (slot : Bool) :=
  I.plan.Valid slot ∧ ∀ i, I.g i <+: I.table i

abbrev MenuClass := {ι : Type} → Menu ι → Prop

def lists (slot early : Bool) (F : MenuClass) : Problem :=
  ⟨slot,.lists early,fun I => I.Listed slot ∧ F I.plan⟩

theorem Input.Listed.grid (hi : I.Listed slot) (e : slot = true) : I.toInstance.Grid := by
  intro i
  have h := (hi.1 i).2.2.2 e
  exact ⟨h.1,fun x hx => h.2 _ ((hi.2 i).subset hx)⟩

theorem Input.Listed.has (hi : I.Listed slot) : I.plan.Has I.p := by
  intro i
  obtain ⟨v,h⟩ := hi.2 i
  exact ⟨I.g i,v,h.symm,I.ne i,rfl⟩

theorem SameFeedback.live {t v : ℝ} (h : SameFeedback A B t) (hv : v < t) (i : ι) :
    v < A.C i ↔ v < B.C i := by
  constructor
  · intro he;by_contra! hn
    rw [h i (Or.inr (hn.trans_lt hv))] at he;exact he.not_ge hn
  · intro he;by_contra! hn
    rw [←h i (Or.inl (hn.trans_lt hv))] at he;exact he.not_ge hn

theorem Cursor.Fits.enlarge {a : Cursor} {g f : Gaps} {x : ℝ} (h : a.Fits g x)
    (hf : g <+: f) : a.Fits f x := ⟨h.exposed.trans hf,h.lo,h.hi⟩

variable [Fintype ι]

theorem list_boards (ha : Feasible I.r I.p A) (hb : Feasible J.r J.p B)
    (hi : I.Listed slot) (hj : J.Listed slot) {t : ℝ} (hp : Published early I J t)
    (hf : SameFeedback A B t) : BoardsAgree I.toInstance J.toInstance A B t := by
  intro v _ hv hx
  have hrel (i : ι) : I.r i ≤ v ↔ J.r i ≤ v := by
    constructor
    · intro he;rw [←(hp i (Or.inr (Or.inl (he.trans_lt hv)))).1];exact he
    · intro he;rw [(hp i (Or.inr (Or.inr (he.trans_lt hv)))).1];exact he
  refine board_eq_of ha hb hx (fun i => and_congr (hrel i) (hf.live hv i)) ?_
  intro i hr ht
  obtain ⟨he,htab⟩ := hp i (Or.inr (Or.inl (hr.trans_lt hv)))
  have hi' := (Cursor.current_fits (I.pos i) (ha.nn i v) ((live_eq ha _ _).mp ht)).enlarge (hi.2 i)
  have hj' := (Cursor.current_fits (J.pos i) (hb.nn i v)
    ((live_eq hb _ _).mp ((hf.live hv i).mp ht))).enlarge (hj.2 i)
  rw [←htab,←hx i] at hj'
  rw [←hx i]
  exact ⟨he,hi'.unique (hi.1 i).2.1 hj'⟩

theorem listed_causal {R : Rule ι} (ha : Executes I.toInstance R A)
    (hb : Executes J.toInstance R B)
    (sa : Stable I.toInstance R) (sb : Stable J.toInstance R)
    (hi : I.Listed slot) (hj : J.Listed slot) {t : ℝ}
    (h : External (.lists early) I J A B t) :
    ∀ i, A.y i t = B.y i t :=
  same_service ha hb sa sb (list_boards ha.feasible hb.feasible hi hj h.1
    (h.2.feedback ha.feasible.ends hb.feasible.ends))

theorem Aligned.list_boards {κ : Type} [Fintype κ] {J : Input κ} {B : Run κ} {t : ℝ}
    (h : Aligned (.lists early) I J A B t)
    (a : Feasible I.r I.p A) (b : Feasible J.r J.p B) (hi : I.Listed slot) (hj : J.Listed slot) :
    MatchBoards I.toInstance J.toInstance I.name J.name A B t := by
  refine match_live a b ?_
  intro v _ hv hx
  refine ⟨h.jobs a.ends b.ends hv,?_⟩
  intro i him j hjm hn
  have he := h.identify ((Run.mem_jobs.mp him).1.trans_lt hv) hn
  have ha := (Cursor.current_fits (I.pos i) (a.nn i v)
    ((live_eq a _ _).mp (Run.mem_jobs.mp him).2)).enlarge (hi.2 i)
  have hb := (Cursor.current_fits (J.pos j) (b.nn j v)
    ((live_eq b _ _).mp (Run.mem_jobs.mp hjm).2)).enlarge (hj.2 j)
  have ht : I.table i = J.table j := he.data
  rw [←ht,←hx _ _ hn] at hb
  rw [←hx _ _ hn]
  exact ⟨he.release,ha.unique (hi.1 i).2.1 hb⟩

def stackPolicy : Policy := ⟨fun I => namedRun I.toInstance I.name 2⟩

theorem stack_serial (K : Problem) : stackPolicy.Serial K :=
  fun I _ => (named_exec I.toInstance I.name 2).serial (named_stack_stable _ _ _)

theorem lists_admissible (F : MenuClass) : Admissible (lists slot early F) stackPolicy := by
  constructor
  · intro ι ft I hi
    change I.Listed slot ∧ _ at hi
    exact ((named_exec I.toInstance I.name 2).legal hi.1.grid).attempt
  · intro ι κ ft ft' I J hi hj t h
    have a := named_exec I.toInstance I.name 2
    have b := named_exec J.toInstance J.name 2
    exact uniform (dispatch 2).sound a b (named_stack_stable _ _ _) (named_stack_stable _ _ _)
      (Aligned.list_boards (early:=early) (slot:=slot) h a.feasible b.feasible hi.1 hj.1)

theorem lists_upper {F : MenuClass} {L : ℝ} (hn : 0 ≤ L)
    (hf : ∀ {ι : Type} (M : Menu ι), M.Valid slot → F M → ∀ i, PrefixBound (M.g i) L) :
    stackPolicy.worst (lists slot early F) ≤ ENNReal.ofReal (24*(1+L)) := by
  refine worst_le (by positivity) ?_
  intro ι ft I hi
  have hp (i : ι) : PrefixBound (I.g i) L := by
    have hh := hf I.plan hi.1.1 hi.2 i
    change PrefixBound (I.table i) L at hh
    obtain ⟨v,e⟩ := hi.1.2 i
    rw [←e] at hh
    exact hh.realized
  refine ⟨(named_exec I.toInstance I.name 2).feasible,?_⟩
  rw [opt_eq I.toInstance]
  exact named_bound _ I.name hn hp (srpt_feasible I.toInstance)

end OFT
