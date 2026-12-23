module

public import OFT.StepLower

/-! The deterministic two-candidate obstruction. Every public offer is
an integral pair of span at most 47/19. A policy may depend on the
whole label set, hence also on the number of jobs. -/
@[expose] public section

noncomputable section
namespace OFT.Pair
open Finset
open scoped Classical

structure Offer where
  r : ℝ
  a : ℝ
  b : ℝ
  long : Bool
  nr : NatTime r
  na : NatTime a
  nb : NatTime b
  pos : 0 < a
  lt : a < b
  span : 19*b ≤ 47*a

def Offer.p (o : Offer) := if o.long then o.b else o.a
def Offer.g (o : Offer) : Gaps := [o.a,o.b-o.a]
def Offer.chain (o : Offer) : Gaps := if o.long then o.g else [o.a]
theorem Offer.pa (o : Offer) : o.a ≤ o.p := by unfold p;split;exact o.lt.le;exact le_rfl
theorem Offer.pb (o : Offer) : o.p ≤ o.b := by unfold p;split;exact le_rfl;exact o.lt.le
theorem Offer.pn (o : Offer) : 0 < o.p := o.pos.trans_le o.pa
theorem Offer.pi (o : Offer) : NatTime o.p := by unfold p;split;exact o.nb;exact o.na
theorem Offer.gpos (o : Offer) : Positive o.g := by
  simp only [g,Positive.cons_iff]
  exact ⟨o.pos,sub_pos.mpr o.lt,by simp [Positive]⟩
theorem Offer.gint (o : Offer) : Integral o.g := by
  intro x h
  simp only [g,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact o.na
  · exact o.nb.sub o.na o.lt.le
theorem Offer.pre (o : Offer) : o.chain <+: o.g := by
  unfold chain;split
  · exact List.prefix_refl _
  · exact List.prefix_append [o.a] [o.b-o.a]
theorem Offer.nonempty (o : Offer) : o.chain ≠ [] := by unfold chain;split <;> simp [g]
@[simp] theorem Offer.length (o : Offer) : o.g.length = 2 := rfl
theorem Offer.sum (o : Offer) : o.chain.sum = o.p := by
  unfold chain p;split <;> simp [g]

def Offer.same (o o' : Offer) := o.r = o'.r ∧ o.a = o'.a ∧ o.b = o'.b

abbrev Data (ι : Type) := ι → Offer
variable {ι : Type}

def release (D : Data ι) (i : ι) := (D i).r
def size (D : Data ι) (i : ι) := (D i).p

def Public (D E : Data ι) (t : ℝ) :=
  ∀ i, (D i).same (E i) ∨ (t ≤ (D i).r ∧ t ≤ (E i).r)

structure Agent (ι : Type) [Fintype ι] where
  run : Data ι → Run ι
  good : ∀ D, Feasible (release D) (size D) (run D)
  online : ∀ D E t, Public D E t → BlindUntil (run D) (run E) t

namespace Agent
variable [Fintype ι] (P : Agent ι) {D E : Data ι} {t : ℝ}

/-- Types may change only before both candidate sizes are reached.
Not yet released jobs may be replaced wholesale. -/
theorem replay (h : ∀ i, D i = E i ∨
    ((D i).same (E i) ∧ (P.run D).y i t < (D i).p ∧ (P.run D).y i t < (E i).p) ∨
    (t ≤ (D i).r ∧ t ≤ (E i).r)) :
    ∀ i, (P.run D).y i t = (P.run E).y i t := by
  have pub : Public D E t := by
    intro i
    rcases h i with he|he|he
    · rw [he];exact Or.inl ⟨rfl,rfl,rfl⟩
    · exact Or.inl he.1
    · exact Or.inr he
  apply unchanged (P.good D) (P.good E) (P.online D E t pub)
  intro i hi
  rcases h i with he|he|he
  · exact False.elim (hi (congrArg Offer.p he))
  · exact he.2
  · rw [(P.good D).start i _ he.1]
    exact ⟨(D i).pn,(E i).pn⟩

end Agent

def input [Fintype ι] (D : Data ι) : Input ι where
  r := release D
  g i := (D i).chain
  rn i := (D i).nr.nn
  pos i := (D i).gpos.prefix (D i).pre
  ne i := (D i).nonempty
  name := defaultNames ι
  table i := (D i).g
  estimate _ := 0

@[simp] theorem input_p [Fintype ι] (D : Data ι) : (input D).p = size D :=
  funext fun i => (D i).sum

theorem listed [Fintype ι] (D : Data ι) (slot : Bool) : (input D).Listed slot :=
  ⟨fun i => ⟨(D i).nr.nn,(D i).gpos,List.cons_ne_nil _ _,fun _ => ⟨(D i).nr,(D i).gint⟩⟩,
    fun i => (D i).pre⟩

end OFT.Pair
