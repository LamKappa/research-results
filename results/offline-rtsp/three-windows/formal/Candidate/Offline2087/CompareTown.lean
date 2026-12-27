import Candidate.Offline2087.EndTurn
namespace Offline2087.Town
open OnlineRTSP OnlineRTSP.Network Quota Island Color
variable {C V : Type} [DecidableEq C] [DecidableEq V] {b : Town C V} {q : Color.Fraction C V}
    {g : Paint C V} {claim : V → C} {K : Nat}


structure Model (b : Town C V) (g : Paint C V) (claim : V → C) (K : Nat) : Prop where
  odd : ∀ i x, Network.odd x (g i)=true → x ∈ b.marks i
  linked : ∀ i, attached (b.marks i) (g i)
  service : ∀ x, x ∈ offered b.marks g (claim x)
  opens : ∀ x, b.live (claim x)=true
  late : ∀ x, b.number x≤b.axis.rank (claim x)
  length : ∀ i, (g i).length≤K
  cost : ∀ i, sumOn (g i) (fare b.d)≤b.sys.budget i
  assigned : ∀ x, x ∉ b.sys.ports → b.sys.eligible (claim x) x=true

theorem Model.comparison (m : b.Model g claim K) (h : b.Ready) :
    b.sys.Comparison g claim := by
  refine ⟨m.assigned,?_,?_,?_⟩
  · intro x _ S t c v p;rw [List.mem_singleton.mp p]
    have a := m.service x
    rcases List.mem_append.mp a with a|a
    · exact t _ (h.includes _ a)
    · exact constant_of_attached (m.linked _) (fun v k => t _ (h.includes _ k)) c _ a
  · intro i S t
    obtain ⟨p,v,_⟩ := match_from_edges b.d (g i)
    rw [←flip_together h.full h.schedule.data.vs_clean (pairing_parity v)]
    apply Join.toggle_all_false
    intro e k
    obtain ⟨u,w⟩ := Comparison.markers v (m.odd i) k
    rw [t _ (h.includes _ u),t _ (h.includes _ w)];rfl
  · intro i;rw [h.metric];exact m.cost i

theorem Model.solvable (m : b.Model g claim K) (h : b.Ready) :
    ∃ f, b.sys.solve=some f ∧ b.sys.Valid f :=
  Color.System.exists_flow h.schedule.data (fun e => by rw [h.metric];exact b.d.pos ..)
    (m.comparison h)

variable (b q K)
def blankRoll : Roll C V :=
  ⟨b,(fun _ => true),b.sys.root,b.ordinary q,b.scale q,b.extent q,1-b.extent q/2,
    Paint.blank,0,2*b.price,K⟩
def tallRoll : Roll C V :=
  ⟨b,b.main q,b.sys.root,b.path q,1,b.h₁ q,b.s₁ q,b.earlier q,
    Pre.reserve b.axis.labels.length b.D b.price,0,K⟩
def shortResult :=
  if b.extent q≤1 then (b.blankRoll q K).simple else (b.blankRoll q K).output
def result :=
  if 36/25 < b.extent q then (b.tallRoll q K).chosen else b.shortResult q K
def certificate := b.sys.solve.map (fun f => b.result f K)
def width (b : Town C V) := (b.axis.labels.length:Rat)
def quota (b : Town C V) :=
  Tail.main+Tail.allowance b.width b.D b.price - 2*b.width*b.price

variable {b q K}

theorem Model.short (m : b.Model g claim K) (q : Fraction C V) :
    (b.blankRoll q K).Compared g claim :=
  ⟨m.odd,m.linked,m.service,m.opens,m.late,m.length,m.cost⟩
theorem Model.long (m : b.Model g claim K) (q : Fraction C V) :
    (b.tallRoll q K).Compared g claim :=
  ⟨m.odd,m.linked,m.service,m.opens,m.late,m.length,m.cost⟩

theorem Ready.blank (h : b.Ready) (v : b.sys.Valid q) (k : b.extent q≤36/25) (K : Nat) :
    (b.blankRoll q K).Base := by
  have u := h.ordinary v
  refine ⟨h,fun _ _ _ => rfl,fun x _ => u.1.mem_iff.mpr (h.full x),u.2.2,?_,?_,?_,?_⟩
  · exact ⟨fun _ => ⟨fun _ => rfl,fun _ _ _ _ k => False.elim (by contradiction)⟩,fun _ _ => rfl⟩
  · intro x t;contradiction
  · intro i
    have z : Paint.bill b.axis b.d Paint.blank i=0 := by
      apply Eq.trans _ (all_zero b.axis.labels)
      apply sumOn_congr;intro j _
      split <;> rfl
    change Paint.bill b.axis b.d Paint.blank i ≤ max 0 _+0
    rw [z];grind
  · change 0≤1-b.extent q/2;grind

attribute [local irreducible] main path earlier h₁ e₀ s₁
set_option maxHeartbeats 500000 in
theorem Ready.tall (h : b.Ready) (v : b.sys.Valid q) (k : 36/25<b.extent q) (K : Nat) :
    (b.tallRoll q K).Base := by
  obtain ⟨a,y,t⟩ := h.earlier v k
  refine ⟨h,fun i x u => h.ports q (x:=x) (h.includes i u),(h.path v k).2,?_,a,?_,t,?_⟩
  · change via b.d b.sys.root b.sys.root (b.path q) ≤ b.h₁ q+0
    rw [(h.path v k).1,Rat.add_zero];exact Rat.le_refl
  · intro x m
    have k₀ : b.main q x=false := m
    exact y x (by rw [off,k₀];rfl)
  · change 0≤b.s₁ q
    have n := (b.nonneg q).2
    have a : 0≤Tail.a := by decide +kernel
    rw [s₁];exact Rat.add_nonneg a n

end Offline2087.Town
