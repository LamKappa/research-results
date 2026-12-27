import Candidate.Offline2087.CompareTown
namespace Offline2087.Town
open OnlineRTSP OnlineRTSP.Network Quota Island Color
variable {C V : Type} [DecidableEq C] [DecidableEq V] {b : Town C V} {q : Color.Fraction C V}
    {g : Paint C V} {claim : V → C} {K : Nat}

def buffer (b : Town C V) := 2*b.price+(2*b.width+2)*b.D
def reserve (b : Town C V) := Pre.reserve b.width b.D b.price+2*b.width*b.D
/-- Exact budget (12), leaving the actual terminal graphs to the caller. -/
def detailed (b : Town C V) :=
  Tail.main+Tail.error b.width b.D b.price-2*b.width*b.price
omit [DecidableEq V] in
theorem Ready.margin (h : b.Ready) : b.D≤b.width*b.D := by
  have p : 1≤b.axis.labels.length := List.length_pos_of_mem (h.axis.full b.axis.seed)
  have w : 1≤b.width := by
    have q := Rat.natCast_le_natCast.mpr p
    rw [Rat.natCast_ofNat] at q;exact q
  have z := Rat.mul_le_mul_of_nonneg_right w h.diameter
  rw [Rat.one_mul] at z;exact z
omit [DecidableEq V] in
theorem Ready.relax (h : b.Ready) : b.detailed≤b.quota := by
  have a := Tail.error_bound b.width b.D b.price Rat.natCast_nonneg h.diameter b.price_nonneg
  unfold detailed quota;grind
theorem allowance {m D P : Rat} (mn : 0≤m) (dn : 0≤D) (pn : 0≤P) :
    52/25+(2*P+(2*m+2)*D) ≤ Tail.main+Tail.error m D P-2*m*P ∧
    Tail.main+3*P+(Pre.reserve m D P+2*m*D) ≤
      Tail.main+Tail.error m D P-2*m*P := by
  have a := Rat.mul_nonneg mn dn
  have b := Rat.mul_nonneg mn pn
  unfold Pre.reserve Tail.error Tail.main Tail.q Tail.p
  grind

theorem Ready.short12 (h : b.Ready) (v : b.sys.Valid q)
    (m : b.Model g claim K) (k : b.extent q≤36/25) :
    b.Complete (b.shortResult q K) b.detailed := by
  let r := b.blankRoll q K
  have y : r.Base := h.blank v k K
  have n : 0≤b.width := Rat.natCast_nonneg
  have p : 52/25+b.buffer≤b.detailed := (allowance n h.diameter b.price_nonneg).1
  have hn : 0≤b.extent q := by
    have a : 0≤(b.L q).staticLength b.d := nn_sum (fun _ _ => b.d.pos ..)
    have t : 0≤((b.L q).dummy b.d).M := nn_sum (fun _ _ => b.d.pos ..)
    unfold extent Channel.Layers.extent;grind
  have md := Rat.mul_nonneg n h.diameter
  have dn := h.diameter
  rw [shortResult];split
  · next t =>
    apply y.simple.weaken
    apply Rat.le_trans _ p
    have u : 1+b.extent q ≤ 52/25 :=
      Tail.single _ 0 _ k (.inl ⟨t,Rat.le_refl⟩)
    change max 1 (1-b.extent q/2)+b.extent q+(0+2*b.price+2*b.D) ≤ _
    unfold buffer;grind
  · next t =>
    have hp : 0<b.extent q := by grind
    obtain ⟨a,c,_⟩ := h.factor v hp
    have u : r.Long := ⟨y,show 1-b.extent q/2<1 by grind,
      show 1-(1-b.extent q/2)≤b.extent q by grind,a,c⟩
    apply (u.output (m.short _)).weaken
    apply Rat.le_trans _ p
    have t₁ : 0<2*r.h := by have := u.pos;grind
    have z : 2*r.h*r.limit≤(1-r.s)*(1-r.s) := by
      rw [Rat.mul_comm,Roll.limit,Rat.div_mul_cancel (Rat.ne_of_gt t₁)]
      exact Rat.le_refl
    have v₀ : r.s+r.h+2*r.limit≤52/25 :=
      Tail.single (b.extent q) r.limit _ k (.inr ⟨by grind,z,Rat.le_refl⟩)
    have slack : r.reserve ≤ b.buffer := by
      change 0+2*b.price+b.width*(2*b.D)≤_
      unfold buffer;grind
    exact Rat.le_trans (Rat.add_le_add_right.mpr v₀) (Rat.add_le_add_left.mpr slack)

theorem tall_lemma {r : Roll C V} {e : Rat} (u : r.Base) (m : r.Compared g claim)
    (eq : r.ρ=1) (cost : via r.b.d r.entry r.entry r.road=r.h)
    (s : r.s=Tail.a+e) (n : 0≤e)
    (lim : r.h+e≤Tail.cap+3*r.b.price) (sl : r.reserve≤r.b.reserve) (sl' : r.add≤r.b.reserve) :
    r.b.Complete r.chosen r.b.detailed := by
  let H := r.h+e
  have rest : H-e=r.h := by unfold H;grind
  have fee : Tail.Q H ≤ Tail.main+3*r.b.price := by
    have one := (Tail.monotone_and_slope _ _ lim).1
    have two := (Tail.monotone_and_slope Tail.cap (Tail.cap+3*r.b.price)
      (by have := r.b.price_nonneg;grind)).2
    have k : Tail.Q Tail.cap<Tail.main := by decide +kernel
    unfold H;grind
  have p : Tail.main+3*r.b.price+r.b.reserve≤r.b.detailed :=
    (allowance (show 0≤r.b.width from Rat.natCast_nonneg) u.good.diameter r.b.price_nonneg).2
  have done {x y : Rat} (f : Tail.Branch H e x) (z : y≤r.b.reserve) : x+y≤r.b.detailed :=
    Rat.le_trans (Rat.add_le_add_right.mpr (Rat.le_trans (Tail.actual_branch _ _ _ n f) fee))
      (Rat.le_trans (Rat.add_le_add_left.mpr z) p)
  rw [Roll.chosen];split
  · next c =>
    have a : r.Long := ⟨u,c.1,c.2,by rw [eq];exact Rat.le_refl,by rw [eq,cost,Rat.one_mul]⟩
    apply (a.output m).weaken
    apply done _ sl
    apply Tail.Branch.rotate (by rw [←s];exact c.1) (by rw [rest,←s];exact c.2)
    rw [rest,←s,a.limit_eq];exact Rat.le_refl
  · next c =>
    apply u.simple.weaken
    apply done _ sl'
    by_cases t : r.s<1
    · exact .short (by grind) (by grind) (by grind)
    · exact .last (by grind) (by grind)

attribute [local irreducible] main path earlier h₁ e₀ s₁
set_option maxHeartbeats 500000 in
theorem Ready.long12 (h : b.Ready) (v : b.sys.Valid q)
    (m : b.Model g claim K) (k : 36/25<b.extent q) :
    b.Complete (b.tallRoll q K).chosen b.detailed := by
  have n : 0≤b.width := Rat.natCast_nonneg
  have md := Rat.mul_nonneg n h.diameter
  have dn := h.diameter
  have margin := h.margin
  have f := (h.residual v k).2
  rw [←prices] at f
  apply tall_lemma (r:=b.tallRoll q K) (h.tall v k K) (m.long q) rfl _ _ (b.nonneg q).2 f
  all_goals simp only [tallRoll,Roll.reserve,Roll.add,s₁]
  all_goals first | exact (h.path v k).1 | unfold reserve width;unfold width at md margin;grind

theorem Ready.twelve (h : b.Ready) (v : b.sys.Valid q) (m : b.Model g claim K) :
    b.Complete (b.result q K) b.detailed := by
  unfold result;split
  · next t => exact h.long12 v m t
  · next t => exact h.short12 v m (by grind)

theorem Ready.short_result (h : b.Ready) (v : b.sys.Valid q)
    (m : b.Model g claim K) (k : b.extent q≤36/25) :
    b.Complete (b.shortResult q K) b.quota :=
  (h.short12 v m k).weaken h.relax

theorem Ready.correct (h : b.Ready) (v : b.sys.Valid q) (m : b.Model g claim K) :
    b.Complete (b.result q K) b.quota := (h.twelve v m).weaken h.relax

theorem Ready.find12 (h : b.Ready) (m : b.Model g claim K) :
    ∃ p, b.certificate K=some p ∧ b.Complete p b.detailed := by
  obtain ⟨f,t,u⟩ := m.solvable h
  exact ⟨_,by rw [certificate,t];rfl,h.twelve u m⟩

theorem Ready.find (h : b.Ready) (m : b.Model g claim K) :
    ∃ p, b.certificate K=some p ∧ b.Complete p b.quota := by
  obtain ⟨f,t,u⟩ := m.solvable h
  exact ⟨_,by rw [certificate,t];rfl,h.correct u m⟩
end Offline2087.Town
