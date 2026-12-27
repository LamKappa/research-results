import Candidate.Offline2087.Terminal
namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network Quota Payment
variable {V : Type} {a b : Parts V} {vs : List V} {o : V}

theorem partCard (full : ∀ v, v ∈ vs) (h : Partition a) :
    a.length ≤ vs.length := by
  have x (C) (m : C ∈ a) : 1 ≤ volume vs C := by
    obtain ⟨v,t⟩ := h.nonempty C m
    exact volume_pos ⟨v,full _,t⟩
  have k := sumOn_mono a x
  have y : sumOn a (volume vs)=sumOn vs (fun _ => 1) := by
    unfold volume
    rw [commute]
    exact sumOn_congr vs (fun v m => h.count _ v m)
  rw [y,sumOn_constant,sumOn_constant,Rat.mul_one,Rat.mul_one] at k
  exact Rat.natCast_le_natCast.mp k

theorem tot_nonneg {l : List (Lot V)} (pos : ∀ t ∈ l, 0 ≤ t.amount) (vs : List V)
    (C : Side V) : debt vs l C ≤ amount l := by
  apply sumOn_mono;intro t h;split
  · exact Rat.le_refl
  · exact pos _ h

theorem contains_active {i : Instance V} {s : State V} {C : Side V}
    (m : C ∈ s.groups) (v : C i.root=true) : C ∈ i.active s :=
  List.mem_filter.mpr ⟨m,by simp [Instance.burning,v]⟩

namespace Instance
variable {i : Instance V} {s : State V}

theorem step_sleep (i : Instance V) (s : State V) :
    (i.step s).asleep=i.inactive s++s.asleep := by
  unfold step;dsimp only;split <;> rfl

theorem amount_step (i : Instance V) (s : State V) :
    amount (i.step s).dual=((i.active s).length:Rat)*i.dt s+amount s.dual := by
  rw [step_dual,amount,sum_append,piece,Segment.lots,sum_map]
  simp only [sumOn_constant];rfl

theorem root_step (t : i.Accurate s) :
    homeAmount i.root (i.step s).dual = i.dt s + homeAmount i.root s.dual := by
  rw [step_dual,homeAmount,sum_append,piece,Segment.lots,sum_map]
  have e : (partsAt (i.active s) i.root).length=1 := by
    have k : partsAt (i.active s) i.root=partsAt s.groups i.root := by
      rw [partsAt,partsAt,active,List.filter_filter]
      apply List.filter_congr;intro C _
      unfold burning;cases C i.root <;> rfl
    rw [k];exact t.parts.parts.one _
  have z := one_card (i.active s) i.root
  rw [e,Rat.natCast_ofNat] at z
  have k : sumOn (i.active s) (fun C => if C i.root then i.dt s else 0)=i.dt s := by
    have q (C : Side V) : (if C i.root then i.dt s else 0)=Quota.bit (C i.root)*i.dt s := by
      unfold Quota.bit;split <;> grind
    rw [sumOn_congr _ (fun C _ => q C),sum_scale,z,Rat.one_mul]
  exact congrArg (·+homeAmount i.root s.dual) k

theorem load_limited (h : i.Accurate s) (e : Edge V)
    (prior : Quota.load s.dual e ≤ 2*homeAmount i.root s.dual) :
    Quota.load (i.step s).dual e ≤ 2*homeAmount i.root (i.step s).dual := by
  rw [new_load,root_step h]
  have u : i.rate s e ≤ 2 := by
    by_cases p : 0 < i.rate s e
    · have b : i.rate s e=1 ∨ i.rate s e=2 :=
        one_or_two h.parts.parts List.filter_sublist p
      grind
    · grind
  have := Rat.mul_le_mul_of_nonneg_left u (duration h)
  grind

theorem amount_bound (a : i.Input) (h : i.Accurate s)
    (b : amount s.dual ≤ (i.vs.length:Rat)*homeAmount i.root s.dual) :
    amount (i.step s).dual ≤ (i.vs.length:Rat)*homeAmount i.root (i.step s).dual := by
  rw [amount_step,root_step h]
  have k : (i.active s).length ≤ i.vs.length :=
    Nat.le_trans (List.length_filter_le ..) (partCard a.full h.parts.parts)
  have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr k) (duration h)
  grind

variable [DecidableEq V]
theorem totals (a : i.Input) (n : Nat) :
    let u := Bit.repeatN i.step (empty i.vs) n
    amount u.dual ≤ (i.vs.length:Rat)*homeAmount i.root u.dual ∧
    ∀ e, Quota.load u.dual e ≤ 2*homeAmount i.root u.dual := by
  induction n with
  | zero =>
    change (0:Rat) ≤ _*0 ∧ ∀ _ : Edge V, (0:Rat) ≤ 2*0
    exact ⟨by grind,fun _ => by grind⟩
  | succ k ih =>
    have t := run_state a (initial_accurate a) k
    exact ⟨amount_bound a t ih.1,fun e => load_limited t e (ih.2 e)⟩

end Instance
end Offline2087.Growth
