import Candidate.Offline2087.SecondPre
namespace Offline2087.Follow
open OnlineRTSP OnlineRTSP.Network Offer Color Channel Quota Island
variable {C V : Type} [DecidableEq C] [DecidableEq V] (b : Town C V) (q : Color.Fraction C V)
def main := side (residual b q) b.sys.root
def off (x : V) := !(main b q x)
def trunk := part (residual b q) (main b q)
def extra := part (residual b q) (off b q)
def e₀ := sumOn (extra b q) (fare b.d)
def h₁ := sumOn (trunk b q) (fare b.d)
def earlier := Island.extend b.axis b.marks (pre b q) (residual b q) (off b q)
def s₁ := Tail.a+e₀ b q
def path := pathOf b.sys.root (trunk b q)

theorem flags : ConstantOn (main b q) (residual b q) := same _ _
theorem other : ConstantOn (off b q) (residual b q) := by
  intro e m;unfold off;rw [flags b q e m]
theorem in_main : main b q b.sys.root=true := Island.self ..
theorem prices : h₁ b q+e₀ b q=sumOn (residual b q) (fare b.d) :=
  complement _ _ _
theorem nonneg : 0≤h₁ b q ∧ 0≤e₀ b q :=
  ⟨nn_sum (fun _ _ => b.d.pos ..),nn_sum (fun _ _ => b.d.pos ..)⟩

variable {b q}
theorem ports (h : b.Ready) (q : Color.Fraction C V) {x : V} (p : x ∈ b.sys.ports) :
    main b q x=true :=
  h.bridge (main b q) (fun _ k => (List.mem_singleton.mp k).symm ▸ in_main b q)
    (fun e m => flags b q e (List.mem_append_right _ (List.mem_append_left _ m))) x p

theorem trunk_ok (h : b.Ready) (v : b.sys.Valid q) (big : 36/25<b.extent q) :
    Packed [b.sys.root] (trunk b q) := by
  refine ⟨part_even (flags b q) (residual_ok h v big).1,?_⟩
  intro S source const e m
  have p : main b q e.1=true := (List.mem_filter.mp m).2
  have k := iff_link.mp p
  have u := k.transport (flags b q) (in_main b q) const
  have t : S e.1=true := u.symm.trans (source _ (.head _))
  exact ⟨t,(const _ m).symm.trans t⟩

theorem path_ok (h : b.Ready) (v : b.sys.Valid q) (big : 36/25<b.extent q) :
    via b.d b.sys.root b.sys.root (path b q)=h₁ b q ∧
      ∀ x, main b q x=true → x ∈ b.sys.root :: path b q := by
  obtain ⟨a,p⟩ := play b.d (trunk_ok h v big)
  refine ⟨a,?_⟩
  intro x r
  by_cases k : x=b.sys.root
  · rw [k];exact .head _
  · exact p x (contact (flags b q) r (iff_link.mp r).symm k)

theorem linking (h : b.Ready) (v : b.sys.Valid q) (big : 36/25<b.extent q) :
    Found b.axis b.marks (pre b q) (residual b q) (off b q) b.first := by
  intro x m
  have n := pre_ok h v big
  have d : side (residual b q) x b.sys.root=false := by
    cases u : side (residual b q) x b.sys.root with
    | false => rfl
    | true =>
      have e : main b q x=true := iff_link.mpr (iff_link.mp u).symm
      unfold off at m;grind
  apply Classical.byContradiction
  intro no
  have seen := contacts h v big x _ (same (residual b q) x) d (by
    intro i k y w
    by_cases r : side (residual b q) x y=true
    · have t : b.live i=true := by
        cases z : b.live i with
        | true => rfl
        | false =>
          have p := n.1.active i z
          rw [p] at w;contradiction
      exact False.elim (no ⟨i,⟨t,y,List.mem_append_right _ w,iff_link.mp r⟩,k⟩)
    · exact Bool.eq_false_iff.mpr r)
  rw [Island.self] at seen;contradiction

theorem early (h : b.Ready) {x : V} (m : off b q x=true) {i : C}
    (p : Has b.axis b.marks (pre b q) (residual b q) x i) :
    b.axis.left i≤Tail.a := by
  by_cases k : Tail.a<b.axis.left i
  · obtain ⟨_,y,z,w⟩ := p
    have t : y ∈ b.marks i := by
      rcases List.mem_append.mp z with a|a
      · exact a
      obtain ⟨u,e⟩ := Pre.ends (c:=b.axis) h.axis k a
      rw [e];exact h.present i u
    have e := ports h q (h.includes _ t)
    have r := w _ (flags b q)
    unfold off at m;grind
  · grind

theorem earlier_ok (h : b.Ready) (v : b.sys.Valid q) (big : 36/25<b.extent q) :
    Paint.Loops b.axis b.marks (earlier b q) ∧
    (∀ x, off b q x=true → ∃ i, b.live i=true ∧ b.number x≤b.axis.rank i ∧
      x ∈ offered b.marks (earlier b q) i) ∧
    ∀ i, Paint.bill b.axis b.d (earlier b q) i ≤ max 0 (s₁ b q-b.axis.left i)+
      Pre.reserve b.axis.labels.length b.D b.price := by
  have t := linking h v big
  have p := pre_ok h v big
  refine ⟨t.closed h.axis (other b q) (residual_ok h v big).1 p.1,
    fun _ m => t.served h.axis (other b q) m,?_⟩
  intro i
  rw [Follow.earlier,Island.extend,Paint.append_bill,s₁]
  have y := p.2 i
  have n := (nonneg b q).2
  by_cases k : Tail.a<b.axis.left i
  · have z (x) (m : off b q x=true) :
        b.axis.rank (Island.last b.axis b.marks (pre b q) (residual b q) x) < b.axis.rank i := by
      have u := early h m (t.assign h.axis m).1
      exact Nat.lt_of_not_ge (fun z => Rat.not_lt.mpr (Rat.le_trans (h.axis.mono z) u) k)
    rw [bill_off _ _ _ _ _ _ z];grind
  · have u : Paint.bill b.axis b.d
        (lots b.axis b.marks (pre b q) (residual b q) (off b q)) i≤e₀ b q :=
      bill_le _ _ _ _ _ h.axis i
    grind
end Offline2087.Follow

