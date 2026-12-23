module

public import OFT.Trim
public import OFT.StepLower

/-! The estimate is public at release. Round it upward only in the
slotted model. Internal operation boundaries below the certified start
are hidden from the dispatcher without changing physical service. -/
@[expose] public section

noncomputable section
namespace OFT
open scoped Classical ENNReal

def rounded (slot : Bool) (x : ℝ) : ℝ := if slot then ⌈x⌉₊ else x

theorem rounded_ge (slot : Bool) (x : ℝ) : x ≤ rounded slot x := by
  cases slot
  · exact le_rfl
  · exact Nat.le_ceil x

theorem rounded_le {slot : Bool} {x y : ℝ} (h : x ≤ y) (hy : slot = true → NatTime y) :
    rounded slot x ≤ y := by
  cases slot
  · exact h
  · obtain ⟨n,rfl⟩ := hy rfl
    change (⌈x⌉₊ : ℝ) ≤ (n:ℝ)
    exact_mod_cast (show ⌈x⌉₊ ≤ n from Nat.ceil_le.mpr h)

namespace Input
variable {ι : Type} {I : Input ι} {i : ι} {slot : Bool} {m : ℕ} {μ : ℝ}

def first (I : Input ι) (i : ι) := (I.g i).head (I.ne i)
def base (I : Input ι) (slot : Bool) (i : ι) :=
  max (I.first i) (rounded slot (I.estimate i))

theorem first_pos (I : Input ι) (i : ι) : 0 < I.first i := I.pos i _ (List.head_mem _)
theorem base_pos (I : Input ι) (slot : Bool) (i : ι) : 0 < I.base slot i :=
  (I.first_pos _).trans_le (le_max_left ..)

theorem first_le (I : Input ι) (i : ι) : I.first i ≤ I.p i := by
  have he : [I.first i] <+: I.g i :=
    ⟨(I.g i).tail,by simp [first,List.cons_head_tail]⟩
  simpa only [List.sum_singleton,Instance.p] using (I.pos i).sum_le he

theorem base_le (hi : (steps slot true m μ).accepts I) (i : ι) :
    I.base slot i ≤ I.p i := by
  apply max_le (I.first_le i)
  exact rounded_le (hi.2.2 rfl i).2.1 (fun h => ((hi.1 h).rp i).2)

def mask (I : Input ι) (slot : Bool) : Instance ι where
  r := I.r
  g i := merge (I.base slot i) (I.g i)
  rn := I.rn
  pos i := Positive.cons_iff.mpr ⟨I.base_pos ..,trim_pos (I.pos i) _⟩
  ne _ := List.cons_ne_nil _ _

theorem mask_p (hi : (steps slot true m μ).accepts I) :
    (I.mask slot).p = I.p :=
  funext fun i => merge_sum (I.pos i) (I.base_pos slot i).le (base_le hi i)

theorem mask_grid (hi : (steps slot true m μ).accepts I)
    (hs : slot = true) : (I.mask slot).Grid := by
  subst slot
  intro i
  obtain ⟨hr,hg⟩ := hi.1 rfl i
  have ha : NatTime (I.first i) := hg _ (List.head_mem _)
  have hb : NatTime (I.base true i) := by
    unfold base
    rcases max_choice (I.first i) (rounded true (I.estimate i)) with h|h
    · rwa [h]
    · rw [h];exact NatTime.nat _
  refine ⟨hr,?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact hb
  · exact trim_nat hg hb _ hx

theorem mask_bound (hi : (steps slot true m μ).accepts I) (hμ : 1 ≤ μ) (i : ι) :
    PrefixBound ((I.mask slot).g i) (min (m:ℝ) μ) := by
  have hl : (merge (I.base slot i) (I.g i)).length ≤ (I.g i).length := by
    have he : I.first i::(I.g i).tail = I.g i := List.cons_head_tail _
    have hh := merge_len ((I.g i).tail) (show I.first i ≤ I.base slot i from le_max_left ..)
    rwa [he] at hh
  have hh : I.estimate i ≤ I.base slot i := (rounded_ge _ _).trans (le_max_right ..)
  have hs : (I.mask slot).p i ≤ μ * I.base slot i := by
    rw [mask_p hi]
    exact (hi.2.2 rfl i).2.2.trans (mul_le_mul_of_nonneg_left hh (by linarith))
  exact (PrefixBound.of_length (hl.trans (hi.2.1 i))).inter
    (PrefixBound.of_span ((I.mask slot).pos i) hs (by linarith))

theorem revealed_first {a : Cursor} {x : ℝ} (h : a.Fits (I.g i) x) :
    I.first i = a.seen.head a.seen_ne := Instance.same_head h.exposed a.seen_ne _

end Input

def estimatePolicy (slot : Bool) : Policy :=
  ⟨fun I => namedRun (I.mask slot) I.name 2⟩

variable {slot : Bool} {m : ℕ} {μ : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {I : Input ι} {J : Input κ}

theorem estimate_legal (hi : (steps slot true m μ).accepts I) :
    Legal slot I.r I.p ((estimatePolicy slot).run I) := by
  rw [← Input.mask_p hi]
  exact (named_exec (I.mask slot) I.name 2).legal (Input.mask_grid hi)

theorem mask_boards (hi : (steps slot true m μ).accepts I) (hj : (steps slot true m μ).accepts J)
    {t : ℝ} {A : Run ι} {B : Run κ} (a : Feasible I.r I.p A) (b : Feasible J.r J.p B)
    (hs : Aligned (.operations true) I J A B t) :
    MatchBoards (I.mask slot) (J.mask slot) I.name J.name A B t := by
  apply match_live (by rw [Input.mask_p hi];exact a) (by rw [Input.mask_p hj];exact b)
  intro v _ hv hx
  refine ⟨hs.jobs a.ends b.ends hv,?_⟩
  intro i hi' j hj' hn
  obtain ⟨hr,hc⟩ := Run.mem_jobs.mp hi'
  obtain ⟨hr',hc'⟩ := Run.mem_jobs.mp hj'
  have he := hs.identify (hr.trans_lt hv) hn
  have hh := he.data.2 v hv
  change I.r i ≤ v at hr
  change J.r j ≤ v at hr'
  simp only [opSignal,ite_eq_left hr,ite_eq_left hr',hc,hc',or_true,ite_true,
    Option.some.injEq,Prod.mk.injEq] at hh
  let c := Cursor.current (I.g i) (A.y i v)
  have ha : c.Fits (I.g i) (A.y i v) := Cursor.current_fits (I.pos i) (a.nn i _) ((live_eq a _ _).mp hc)
  have hb : c.Fits (J.g j) (B.y j v) := by
    unfold c;rw [hh.2]
    exact Cursor.current_fits (J.pos j) (b.nn j _) ((live_eq b _ _).mp hc')
  have hbase : I.base slot i = J.base slot j := by
    rw [Input.base,Input.base,Input.revealed_first ha,Input.revealed_first hb,he.data.1 rfl]
  refine ⟨he.release,?_⟩
  exact (Cursor.mask_current (I.pos i) ha (I.base_pos slot i)).trans
    ((show c.masked (I.base slot i) (A.y i v) = c.masked (J.base slot j) (B.y j v) by
      rw [hbase,hx _ _ hn]).trans (Cursor.mask_current (J.pos j) hb (J.base_pos slot j)).symm)

end OFT
