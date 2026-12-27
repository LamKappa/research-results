import Candidate.Offline2087.HighArcs
namespace Offline2087.Follow
open OnlineRTSP OnlineRTSP.Network Channel Offer Quota Island

variable {C V : Type} [DecidableEq C] [DecidableEq V] {b : Town C V}
    {q : Color.Fraction C V} {t : Circle.Cell} {u : Tape V} {i j : ArcId V}
    {x y : V} {r : Entry V} {K : Nat}

def revisit (b : Town C V) (q : Color.Fraction C V) (K : Nat) : Roll C V :=
  ⟨b,main b q,b.sys.root,path b q,1,h₁ b q,s₁ b q,earlier b q,
    Pre.reserve b.axis.labels.length b.D b.price,0,K⟩

/-- Only vertices with a genuinely late descendant need a connection
back to the main component. The connector itself is a real tree. -/
structure Useful (r : Roll C V) (u : Tape V) : Prop where
  fromA : Tail.a≤r.s
  links : ∀ e∈r.b.tree, r.central e.1=true ∧ r.central e.2=true
  live : ∀ i∈u, r.s<peak r.b u (orient i).2 →
    r.central (orient i).1=true ∧ r.central (orient i).2=true
  original : ∀ x, r.s<r.b.release x → ∀ P : V → Prop,
    (∀ y∈r.b.sys.ports, P y) →
    (∀ i∈u, P (orient i).1 → P (orient i).2) → P x

theorem on_tree (h : b.Ready) (q : Color.Fraction C V) (e : Edge V) (m : e∈b.tree) :
    main b q e.1=true ∧ main b q e.2=true :=
  h.attached (main b q) (fun _ j => by rw [List.mem_singleton.mp j];exact in_main b q)
    (fun v n => flags b q v (List.mem_append_right _ (List.mem_append_left _ n))) e m

theorem ancestry (h : b.Ready) (v : b.sys.Valid q) (big : 36/25<b.extent q) (x : V)
    (t : Tail.a<b.release x) (P : V → Prop) (base : ∀ y∈b.sys.ports, P y)
    (step : ∀ i∈forest b q, P (orient i).1 → P (orient i).2) : P x := by
  let z := (record b q).1
  let l := stage b q z.1
  have u : l.Good := turned (h.timed v).toGood _ _ _
  have w : z.2∈l.all := (phase h v big).2.2
  apply u.reached w x P _ (fun i m _ => step i m)
  intro y a
  rcases a with p|⟨s,k,r,hit⟩
  · exact base y p
  · have due := h.clocks q x s k r
    change Circle.onTime s.clock (seenAt (b.L q) b.d (b.rotation q) z y)=true at hit
    let time := seenAt (b.L q) b.d (b.rotation q) z y
    have a : time<Tail.a ∧ s.clock≤time := by
      change Circle.onTime s.clock time=true at hit
      have := Tail.windows
      simp only [Circle.onTime,Circle.early,Circle.rear,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hit
      grind
    exact False.elim (by grind)

theorem original (h : b.Ready) (v : b.sys.Valid q) (big : 36/25<b.extent q) (K : Nat) :
    Useful (revisit b q K) (forest b q) := by
  have start : Tail.a≤s₁ b q := by have := (nonneg b q).2;unfold s₁;grind
  refine ⟨start,on_tree h q,?_,?_⟩
  · intro i m t
    exact in_component h v big m (by change s₁ b q<peak b (forest b q) (orient i).2 at t;grind)
  · intro x k
    exact ancestry h v big x (by change s₁ b q<b.release x at k;grind)

attribute [local irreducible] main path earlier h₁ e₀ s₁
theorem ready (h : b.Ready) (v : b.sys.Valid q) (big : 36/25<b.extent q) (K : Nat) :
    (revisit b q K).Base := by
  obtain ⟨a,y,t⟩ := earlier_ok h v big
  refine ⟨h,fun i x u => ports h q (x:=x) (h.includes i u),(path_ok h v big).2,?_,a,?_,t,?_⟩
  · change via b.d b.sys.root b.sys.root (path b q) ≤ h₁ b q+0
    rw [(path_ok h v big).1,Rat.add_zero];exact Rat.le_refl
  · intro x m
    have k : main b q x=false := m
    exact y x (by rw [off,k];rfl)
  · change 0≤s₁ b q
    rw [s₁];exact Rat.add_nonneg (by decide +kernel) (nonneg b q).2

end Offline2087.Follow
