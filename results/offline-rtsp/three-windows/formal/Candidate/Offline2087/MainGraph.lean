import Candidate.Offline2087.DispatchBill
import Candidate.Offline2087.PreProof
namespace Offline2087.Town
open OnlineRTSP OnlineRTSP.Network Offer Color Channel Quota Island
variable {C V : Type} [DecidableEq C] [DecidableEq V] (b : Town C V) (q : Color.Fraction C V)
def main := side (b.residual q) b.sys.root
def off (x : V) := !(b.main q x)
def trunk := part (b.residual q) (b.main q)
def extra := part (b.residual q) (b.off q)
def e₀ := sumOn (b.extra q) (fare b.d)
def h₁ := sumOn (b.trunk q) (fare b.d)
def earlier := extend b.axis b.marks (b.pre q) (b.residual q) (b.off q)
def s₁ := Tail.a+b.e₀ q
def path := pathOf b.sys.root (b.trunk q)

theorem flags : ConstantOn (b.main q) (b.residual q) := same _ _
theorem other : ConstantOn (b.off q) (b.residual q) := by
  intro e m;unfold off;rw [flags b q e m]
theorem in_main : b.main q b.sys.root=true := Island.self ..
theorem prices : b.h₁ q+b.e₀ q=sumOn (b.residual q) (fare b.d) :=
  complement _ _ _
theorem nonneg : 0≤b.h₁ q ∧ 0≤b.e₀ q :=
  ⟨nn_sum (fun _ _ => b.d.pos ..),nn_sum (fun _ _ => b.d.pos ..)⟩

variable {b q}
theorem Ready.ports (h : b.Ready) (q : Color.Fraction C V) {x : V} (p : x ∈ b.sys.ports) :
    b.main q x=true :=
  h.bridge (b.main q) (fun _ k => (List.mem_singleton.mp k).symm ▸ b.in_main q)
    (fun e m => b.flags q e (List.mem_append_right _ (List.mem_append_left _ m))) x p

theorem Ready.trunk (h : b.Ready) (v : b.sys.Valid q) (big : 36/25<b.extent q) :
    Packed [b.sys.root] (b.trunk q) := by
  refine ⟨part_even (b.flags q) (h.residual v big).1,?_⟩
  intro S source const e m
  have p : b.main q e.1=true := (List.mem_filter.mp m).2
  have k := iff_link.mp p
  have u := k.transport (b.flags q) (b.in_main q) const
  have t : S e.1=true := u.symm.trans (source _ (.head _))
  exact ⟨t,(const _ m).symm.trans t⟩

theorem Ready.path (h : b.Ready) (v : b.sys.Valid q) (big : 36/25<b.extent q) :
    via b.d b.sys.root b.sys.root (b.path q)=b.h₁ q ∧
      ∀ x, b.main q x=true → x ∈ b.sys.root :: b.path q := by
  obtain ⟨a,p⟩ := play b.d (h.trunk v big)
  refine ⟨a,?_⟩
  intro x r
  by_cases k : x=b.sys.root
  · rw [k];exact .head _
  · exact p x (contact (b.flags q) r (iff_link.mp r).symm k)

theorem Ready.linked (h : b.Ready) (v : b.sys.Valid q) (big : 36/25<b.extent q) :
    Found b.axis b.marks (b.pre q) (b.residual q) (b.off q) b.first := by
  intro x m
  have n := h.pre v big
  have d : side (b.residual q) x b.sys.root=false := by
    cases u : side (b.residual q) x b.sys.root with
    | false => rfl
    | true =>
      have e : b.main q x=true := iff_link.mpr (iff_link.mp u).symm
      unfold off at m;grind
  apply Classical.byContradiction
  intro no
  have seen := h.contacts v big x _ (same (b.residual q) x) d (by
    intro i k y w
    by_cases r : side (b.residual q) x y=true
    · have t : b.live i=true := by
        cases z : b.live i with
        | true => rfl
        | false =>
          have p := n.1.active i z
          rw [p] at w;contradiction
      exact False.elim (no ⟨i,⟨t,y,List.mem_append_right _ w,iff_link.mp r⟩,k⟩)
    · exact Bool.eq_false_iff.mpr r)
  rw [Island.self] at seen;contradiction

theorem Ready.early (h : b.Ready) {x : V} (m : b.off q x=true) {i : C}
    (p : Has b.axis b.marks (b.pre q) (b.residual q) x i) :
    b.axis.left i≤Tail.a := by
  by_cases k : Tail.a<b.axis.left i
  · obtain ⟨_,y,z,w⟩ := p
    have t : y ∈ b.marks i := by
      rcases List.mem_append.mp z with a|a
      · exact a
      obtain ⟨u,e⟩ := Pre.ends (c:=b.axis) h.axis k a
      rw [e];exact h.present i u
    have e := h.ports q (h.includes _ t)
    have r := w _ (b.flags q)
    unfold off at m;grind
  · grind

theorem Ready.earlier (h : b.Ready) (v : b.sys.Valid q) (big : 36/25<b.extent q) :
    Paint.Loops b.axis b.marks (b.earlier q) ∧
    (∀ x, b.off q x=true → ∃ i, b.live i=true ∧ b.number x≤b.axis.rank i ∧
      x ∈ offered b.marks (b.earlier q) i) ∧
    ∀ i, Paint.bill b.axis b.d (b.earlier q) i ≤ max 0 (b.s₁ q-b.axis.left i)+
      Pre.reserve b.axis.labels.length b.D b.price := by
  have t := h.linked v big
  have p := h.pre v big
  refine ⟨t.closed h.axis (b.other q) (h.residual v big).1 p.1,
    fun _ m => t.served h.axis (b.other q) m,?_⟩
  intro i
  rw [Town.earlier,Island.extend,Paint.append_bill,s₁]
  have y := p.2 i
  have n := (b.nonneg q).2
  by_cases k : Tail.a<b.axis.left i
  · have z (x) (m : b.off q x=true) :
        b.axis.rank (Island.last b.axis b.marks (b.pre q) (b.residual q) x) < b.axis.rank i := by
      have u := h.early m (t.assign h.axis m).1
      exact Nat.lt_of_not_ge (fun z => Rat.not_lt.mpr (Rat.le_trans (h.axis.mono z) u) k)
    rw [bill_off _ _ _ _ _ _ z];grind
  · have u : Paint.bill b.axis b.d
        (lots b.axis b.marks (b.pre q) (b.residual q) (b.off q)) i≤b.e₀ q :=
      bill_le _ _ _ _ _ h.axis i
    grind
end Offline2087.Town
