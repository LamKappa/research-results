import Candidate.Offline2087.QuotaWalk
import Candidate.CoefficientWidth

/-! Auxiliary bit bounds on every stored growth duration. Use the
coefficient invariant of D.5, without charging rational operations as
unit-cost instructions. -/
namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network Quota

variable {E : Type}

def payWidth (n k B w c : Nat) :=
  B+w+(n*(B+c+1)+1)+1 + (1+k*2)

theorem Test.width_value {T : Test E} {S : List E} {a b y z : Rat} {k B L C : Nat}
    (value : T.Twin a b S k B y z) (fits : B ≤ T.B) (bound : k ≤ L)
    (price : ∀ e ∈ T.l, width (T.c e) ≤ C) :
    width y ≤ payWidth T.l.length L (digits T.B) (width a) C := by
  obtain ⟨r,h,_,eq,_⟩ := value
  have u : width (r.a:Rat) ≤ digits T.B := by
    rw [Polytope.width_int];exact digits_mono (Nat.le_trans h.1 fits)
  have v : width (dot T.l r.u T.c) ≤ T.l.length*(digits T.B+C+1)+1 := by
    apply Polytope.sum_width
    intro e m
    apply Nat.le_trans (width_mul ..)
    rw [Polytope.width_int]
    exact Nat.add_le_add (digits_mono (Nat.le_trans (h.2 e) fits)) (price e m)
  have priceSize : width (r.eval T.l T.c a) ≤
      digits T.B+width a+(T.l.length*(digits T.B+C+1)+1)+1 := by
    apply Nat.le_trans (width_add _ _)
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_trans (width_mul ..)
      (Nat.add_le_add u (Nat.le_refl _))) v) (Nat.le_refl _)
  have p : 0 < ((2^k:Nat):Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  have t : y=r.eval T.l T.c a/((2^k:Nat):Rat) := by
    rw [←eq,Rat.mul_comm _ y,Rat.mul_div_cancel (Rat.ne_of_gt p)]
  rw [t]
  apply Nat.le_trans (width_div ..)
  apply Nat.add_le_add priceSize
  rw [Polytope.width_nat]
  apply Nat.le_trans (Polytope.digits_pow ..)
  have two : digits 2=2 := by decide +kernel
  rw [two];omega

variable {V : Type} [DecidableEq V] {b : Scene V} {a : Rat} {s : State V}

def Scene.rateWidth (b : Scene V) (a : Rat) (C : Nat) :=
  payWidth b.test.l.length b.steps (digits b.test.B) (width a) C

theorem widths (h : b.Ready) (p : 0 ≤ a) (gen : ¬ SmallPoint b.test.height a)
    {C : Nat} (price : ∀ e ∈ b.test.l, width (b.test.c e) ≤ C)
    (k : Nat) (m : k ≤ b.steps) :
    let s := Bit.repeatN (b.atPrice a).step (empty b.vs) k
    (∃ t, Parallel b a a s t k) ∧ ∀ t ∈ s.dual, width t.amount ≤ b.rateWidth a C := by
  induction k with
  | zero =>
    exact ⟨⟨_,begin_run h p p⟩,fun _ q => False.elim (by contradiction)⟩
  | succ k ih =>
    obtain ⟨⟨t,f⟩,z⟩ := ih (by omega)
    obtain ⟨δ,w⟩ := forecast h f
    have fit := h.fits (show k≤b.steps by omega)
    have scope : Scope b a a k := ⟨h,p,p,⟨gen,fun _ b => by grind⟩,fit⟩
    refine ⟨⟨_,advance scope f w⟩,?_⟩
    intro c u
    rw [Bit.repeatN,Instance.step_dual] at u
    rcases List.mem_append.mp u with q|q
    · obtain ⟨B,_,rfl⟩ := List.mem_map.mp q
      exact Test.width_value w.times (by omega) m price
    · exact z _ q

theorem sizes {i : Instance V} (a : i.Input) (k : Nat) :
    let s := Bit.repeatN i.step (empty i.vs) k
    s.groups.length ≤ i.vs.length ∧ s.bought.length ≤ k ∧
    s.dual.length ≤ i.vs.length*k ∧ s.asleep.length ≤ i.vs.length*k := by
  induction k with
  | zero =>
    simp [Bit.repeatN,empty,singles,State.dual,history]
  | succ k ih =>
    let s := Bit.repeatN i.step (empty i.vs) k
    have h : i.Accurate s := Instance.run_state a (Instance.initial_accurate a) k
    obtain ⟨u,v,g,r⟩ := ih
    have len : s.groups.length ≤ i.vs.length := u
    change (i.step s).groups.length ≤ _ ∧ (i.step s).bought.length ≤ _ ∧
      (i.step s).dual.length ≤ _ ∧ (i.step s).asleep.length ≤ _
    refine ⟨partCard a.full (Instance.round a h).parts.parts,?_,?_,?_⟩
    · change s.bought.length ≤ k at v
      unfold Instance.step;dsimp only;split <;> (try simp only [List.length_cons]) <;> omega
    · have c : (i.active s).length ≤ s.groups.length := List.length_filter_le ..
      change s.dual.length ≤ _ at g
      rw [Instance.step_dual,List.length_append,Instance.piece,Segment.lots,
        List.length_map,Nat.mul_succ];dsimp only;omega
    · change s.asleep.length ≤ _ at r
      have c : (i.inactive s).length ≤ s.groups.length := List.length_filter_le ..
      rw [Instance.step_sleep,List.length_append,Nat.mul_succ];omega
end Offline2087.Growth
