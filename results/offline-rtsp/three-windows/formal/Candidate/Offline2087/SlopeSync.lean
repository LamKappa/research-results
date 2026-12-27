import Candidate.Offline2087.SlopeLocks
namespace Offline2087.Parametric
open OnlineRTSP OnlineRTSP.Network Growth Quota

variable {V : Type} {b : Scene V} {x y : Rat} {k : Nat} {u v : Growth.State V}
/-- Here all current blocks, including the root block, may be tested.
The signs of root balances are harmless extra comparisons. -/
structure Pairing (b : Scene V) (x y : Rat) (k : Nat) (u v : Growth.State V) : Prop where
  groups : u.groups=v.groups
  bought : u.bought=v.bought
  stops : u.asleep=v.asleep
  firstOK : (b.atPrice x).Accurate u
  lastOK : (b.atPrice y).Accurate v
  loads : ∀ e, b.test.Twin x y b.test.l k (b.span k)
    (Quota.load u.dual e) (Quota.load v.dual e)
  funds : ∀ C∈u.groups, b.test.Twin x y b.test.l k (b.span k)
    ((b.atPrice x).bank u C) ((b.atPrice y).bank v C)

theorem origin [DecidableEq V] (h : b.Ready) (p : 0≤x) (q : 0≤y) :
    Pairing b x y 0 (Growth.empty b.vs) (Growth.empty b.vs) := by
  refine ⟨rfl,rfl,rfl,Instance.initial_accurate (h.data p),Instance.initial_accurate (h.data q),
    fun _ => Growth.Test.Twin.zero ..,fun C _ => ?_⟩
  have d (a : Rat) : (b.atPrice a).bank (Growth.empty b.vs) C=a*(b.mass C:Rat) := by
    rw [Instance.bank]
    change a*region b.vs b.reward C-0=_
    rw [b.reward_int];grind
  rw [d,d]
  exact (Growth.Test.Twin.from_int _ _ _ _ (b.mass C)).relax
    (by rw [Scene.span,Nat.pow_zero,Nat.one_mul];have := b.mass_le C;omega)

namespace Pairing
variable (p : Pairing b x y k u v) (h : b.Ready)
include p
theorem marks (m : 16*b.span k≤b.test.B) :
    Lock b x y (burnList (b.atPrice x) u) (burnList (b.atPrice y) v) := by
  suffices ∀ l : Parts V, l⊆u.groups →
      Lock b x y (l.map ((b.atPrice x).bank u)) (l.map ((b.atPrice y).bank v)) by
    unfold burnList;rw [←p.groups];exact this _ (fun _ k => k)
  intro l
  induction l with
  | nil => exact fun _ => .nil
  | cons C l ih =>
    intro sub
    exact .more ⟨k,(p.funds C (sub (.head _))).relax (by omega)⟩
      (fun _ => ih (fun _ x => sub (.tail _ x)))

include h in
theorem offers [DecidableEq V] (cost : (b.atPrice x).active u=(b.atPrice y).active v) :
    Tagged b x y k ((b.atPrice x).events u) ((b.atPrice y).events v) := by
  let i := b.atPrice x
  let j := b.atPrice y
  have eq : i.rate u=j.rate v := by
    unfold Instance.rate;rw [cost]
  apply Tagged.append
  · change Tagged _ _ _ _ (i.links u) (j.links v)
    unfold Instance.links
    have q : i.vs=j.vs := rfl
    rw [←eq,←q]
    apply Tagged.collect
    intro e t
    have pos : 0 < i.rate u e := of_decide_eq_true (List.mem_filter.mp t).2
    have d : i.rate u e=1 ∨ i.rate u e=2 :=
      one_or_two p.firstOK.parts.parts List.filter_sublist pos
    have c := Growth.earned (α:=x) (β:=y) (T:=b.test) h.simple (h.member e) (h.member e) k
    change Link b x y k (i.delay u e) (j.delay v e)
    unfold Instance.delay
    rw [←eq]
    exact ((c.sub (p.loads e)).quotient d).relax (by have := b.scale_le k;omega)
  · unfold Instance.stops;rw [←cost]
    apply Tagged.collect
    intro C m
    exact (p.funds C (List.mem_filter.mp (List.mem_filter.mp m).1).1).next.relax (by omega)

theorem increment (l : 0≤x) (r : 0≤y) (data : b.Ready)
    (active : (b.atPrice x).active u=(b.atPrice y).active v)
    (dt : Link b x y k ((b.atPrice x).dt u) ((b.atPrice y).dt v))
    (C : Side V) (m : C∈u.groups) :
    let i := b.atPrice x
    let j := b.atPrice y
    b.test.Twin x y b.test.l (k+1) (6*b.span k) (i.bank (i.step u) C) (j.bank (j.step v) C) := by
  have s := (Instance.growth_budget (data.data l) p.firstOK).2.2 C m
  have t := (Instance.growth_budget (data.data r) p.lastOK).2.2 C (p.groups ▸ m)
  rw [←active] at t
  let i := b.atPrice x
  let j := b.atPrice y
  have scalar (n d w : Rat) : n-(w+d)=n-d-w := by grind
  have w : i.bank (i.step u) C=i.bank u C-
      (if (i.active u).any (fun D => inside b.vs D C) then i.dt u else 0) := by
    unfold Instance.bank
    rw [s];exact scalar ..
  have z : j.bank (j.step v) C=j.bank v C-
      (if (i.active u).any (fun D => inside b.vs D C) then j.dt v else 0) := by
    unfold Instance.bank;rw [t];exact scalar ..
  change b.test.Twin x y b.test.l _ _ (i.bank (i.step u) C) (j.bank (j.step v) C)
  rw [w,z]
  have base := (p.funds C m).next
  split
  · exact (base.sub dt).relax (by omega)
  · have sub (a : Rat) : a-0=a := by grind
    rw [sub,sub];exact base.relax (by omega)

theorem updated (l : 0≤x) (r : 0≤y) (data : b.Ready)
    (active : (b.atPrice x).active u=(b.atPrice y).active v)
    (dt : Link b x y k ((b.atPrice x).dt u) ((b.atPrice y).dt v))
    {C : Side V} (m : C∈((b.atPrice x).step u).groups) :
    let i := b.atPrice x
    let j := b.atPrice y
    b.test.Twin x y b.test.l (k+1) (b.span (k+1)) (i.bank (i.step u) C) (j.bank (j.step v) C) := by
  let i := b.atPrice x
  let j := b.atPrice y
  have d := p.increment l r data active dt
  have e : (i.step u).groups=match (i.winner u).1 with
    | none => u.groups
    | some a => fuse u.groups a := by
      unfold Instance.step;dsimp only;cases (i.winner u).1 <;> rfl
  change C∈(i.step u).groups at m
  rw [e] at m
  cases a : (i.winner u).1 with
  | none => rw [a] at m;exact (d C m).relax (by rw [b.next];omega)
  | some w =>
    obtain ⟨X,Y,L,h⟩ := p.firstOK.parts.parts.split (Instance.buy a).1
    rw [a] at m;change C∈fuse u.groups w at m
    rw [h.next] at m
    rcases List.mem_cons.mp m with eq|t
    · subst C
      have sep := h.separate p.firstOK.parts.parts
      have r₁ : compatible (i.step u).dual X :=
        (Instance.growth_budget (data.data l) p.firstOK).2.1 X h.pair.1
      have r₂ : compatible (j.step v).dual X :=
        (Instance.growth_budget (data.data r) p.lastOK).2.1 X (by rw [←p.groups];exact h.pair.1)
      change b.test.Twin _ _ _ _ _ (i.bank _ _) (j.bank _ _)
      rw [merge_balance (i:=i) data.full r₁ sep,merge_balance (i:=j) data.full r₂ sep]
      exact ((d X h.pair.1).add (d Y h.pair.2)).relax (by rw [b.next];omega)
    · exact (d C (h.old_member t)).relax (by rw [b.next];omega)

theorem wind (l : 0≤x) (r : 0≤y) (data : b.Ready)
    (active : (b.atPrice x).active u=(b.atPrice y).active v)
    (inactive : (b.atPrice x).inactive u=(b.atPrice y).inactive v)
    (dt : similar b x y k ((b.atPrice x).winner u) ((b.atPrice y).winner v)) :
    Pairing b x y (k+1) ((b.atPrice x).step u) ((b.atPrice y).step v) := by
  obtain ⟨a,c,d⟩ := stepping p.groups p.bought p.stops inactive dt.1
  refine ⟨a,c,d,Instance.round (data.data l) p.firstOK,Instance.round (data.data r) p.lastOK,
    fun e => ?_,fun _ m => p.updated l r data active dt.2 m⟩
  have z : (b.atPrice x).rate u=(b.atPrice y).rate v := by unfold Instance.rate;rw [active]
  have speed := rate_options p.firstOK.parts.parts
    (replay (b.atPrice x) u ((b.atPrice x).dt u)) e
  have w : (b.atPrice x).rate u e=0 ∨ (b.atPrice x).rate u e=1 ∨ (b.atPrice x).rate u e=2 := speed
  have t : b.test.Twin x y b.test.l (k+1) (4*b.span k)
      ((b.atPrice x).dt u) ((b.atPrice y).dt v) := dt.2
  rw [Instance.new_load,Instance.new_load,←z]
  exact ((t.mulCount w).add (p.loads e).next).relax (by rw [b.next];omega)
end Pairing
end Offline2087.Parametric
