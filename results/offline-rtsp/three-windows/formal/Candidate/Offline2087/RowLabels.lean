import Candidate.Offline2087.StagesFlow
namespace Offline2087.Channel
open OnlineRTSP OnlineRTSP.Network Offer Distribution

variable {V : Type} [DecidableEq V] {l : List Slot} {t : Table (Tape V)}
    {a : Tape V} {g : Graph V} {s : Slot} {x : V} {L : Layers V}

theorem sure {A : Type} {l : Table A} (n : normalized l) {P : A → Bool}
    (k : 1 ≤ Distribution.mass l P) (v) (m : v ∈ l) : P v.1=true := by
  let f := fun t : A × Rat => if P t.1 then 0 else t.2
  have nonnegative (u) (p : u ∈ l) : 0 ≤ f u := by
    have := n.1 u p;unfold f;split <;> grind
  have eq : Distribution.mass l P + sumOn l f = 1 := by
    rw [←n.2,Distribution.mass,←sumOn_add]
    apply sumOn_congr;intro _ _
    unfold f;split <;> grind
  have e := Payment.member_le nonnegative m
  have := n.1 v m;unfold f at e;grind

namespace Layers

def rootAfter (L : Layers V) (s : Slot) (x : V) :=
  x ∈ L.ports ∨ ∃ q ∈ L.slots, s.number ≤ q.number ∧ L.actual q x=true

def available (L : Layers V) (a : Tape V) (s : Slot) (x : V) :=
  L.rootAfter s x ∨ ∃ i ∈ a, s.number ≤ i.1.number ∧ (orient i).2=x

/-- Later elements of the list were discovered earlier; this order itself
is a certificate that the directed graph is a forest. -/
inductive Routed (L : Layers V) : Tape V → Prop where
  | nil : Routed L []
  | cons {i : ArcId V} {a : Tape V}
      (past : Routed L a) (valid : i.1 ∈ L.slots)
      (fresh : ¬uses a (orient i).2)
      (place : (orient i).2 ∉ L.ports)
      (unseen : L.actual i.1 (orient i).2=false)
      (due : L.need (orient i).2 ≤ i.1.number)
      (source : L.available a i.1 (orient i).1) :
      Routed L (i::a)

def InRange (a : Tape V) (l : List Slot) := ∀ i ∈ a, i.1 ∈ l

omit [DecidableEq V] in
theorem Routed.simple (h : L.Routed a) : (a.map (fun i => (orient i).2)).Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @cons i a _ _ f _ _ _ _ ih =>
    exact List.nodup_cons.mpr ⟨fun k => f (List.mem_map.mp k),ih⟩

omit [DecidableEq V] in
theorem Routed.details (h : L.Routed a) {i : ArcId V} (m : i ∈ a) :
    i.1 ∈ L.slots ∧ (orient i).2 ∉ L.ports ∧ L.actual i.1 (orient i).2=false ∧
    L.need (orient i).2 ≤ i.1.number := by
  induction h with
  | nil => contradiction
  | cons _ u _ p n d _ ih =>
    rcases List.mem_cons.mp m with rfl|q
    · exact ⟨u,p,n,d⟩
    · exact ih q

omit [DecidableEq V] in
theorem Routed.clean (h : L.Routed a) : a.Nodup :=
  (List.pairwise_map.mp h.simple).imp (fun heq eq => heq (by rw [eq]))

omit [DecidableEq V] in
theorem Routed.none (h : L.Routed a) {i : ArcId V} (hit : L.actual i.1 (orient i).2=true) :
    i ∉ a := fun m => by have := (h.details m).2.2.1;grind

theorem Good.past_zero (h : L.Good) {pre : List Slot} (eq : L.slots=pre++s::l)
    (late : s.number<L.need x) (site : x ∉ L.ports) : L.target l x=1 := by
  have m : ∀ r ∈ pre, r.number ≤ s.number := by
    have u := h.rank
    rw [eq,List.pairwise_append] at u
    exact fun r t => u.2.2 r t s (.head _)
  have v (r) (t : r ∈ pre++[s]) : L.demand r x=0 := by
    have in₀ : r ∈ L.slots := by rw [eq];simp only [List.mem_append,List.mem_cons];grind
    have p := h.order r in₀ x
    have n := (h.demand _ in₀ x).1
    have lo : r.number ≤ s.number := by
      rcases List.mem_append.mp t with a|a
      · exact m r a
      · rw [List.mem_singleton.mp a];omega
    by_cases k : 0<L.demand r x
    · have := p k;omega
    · grind
  have k := h.sum x
  rw [eq,show pre++s::l=(pre++[s])++l by simp,target,sum_append,sumOn_congr _ v,
    all_zero,Rat.zero_add,ite_eq_right site] at k
  exact k

theorem Good.extend_routed (h : L.Good) {pre : List Slot} (eq : L.slots=pre++s::l)
    (old : L.Routed a) (in₀ : InRange a l)
    (known : ∀ v, L.target l v=1 → L.base l a v=true)
    (graft : Split.Branch (L.base (s::l) a) g) :
    L.Routed (Channel.append L.vs s (a,g)) ∧ InRange (Channel.append L.vs s (a,g)) (s::l) := by
  have node : s ∈ L.slots := by rw [eq];exact List.mem_append_right _ (.head _)
  have later (q) (m : q ∈ s::l) : s.number≤q.number := by
    rcases List.mem_cons.mp m with x|k
    · rw [x];omega
    have t := h.rank
    rw [eq,List.pairwise_append,List.pairwise_cons] at t
    exact t.2.1.1 q k
  have full : ∀ q ∈ s::l, q ∈ L.slots := by
    intro q t;rw [eq];exact List.mem_append_right _ t
  induction graft with
  | empty => exact ⟨old,fun i m => .tail _ (in₀ i m)⟩
  | @grow l' e _ parent fresh ih =>
    let w := Channel.append L.vs s (a,l')
    obtain ⟨p,y⟩ := ih
    have enter (v) : L.base (s::l) w v=Split.reached (L.base (s::l) a) l' v :=
      L.membership L.vs s (s::l) (a,l') v
    have f : L.base (s::l) w e.2=false := (enter _).trans fresh
    have t : L.base (s::l) w e.1=true := (enter _).trans parent
    have miss : ¬uses w e.2 ∧ e.2 ∉ L.ports ∧ L.actual s e.2=false := by
      rw [←enters]
      simp only [base,rootAt,List.any_cons] at f;grind
    have early : L.need e.2 ≤ s.number := by
      by_cases m : s.number<L.need e.2
      · have k := known _ (h.past_zero eq m miss.2.1)
        have q : L.base (s::l) a e.2=false := by unfold Split.reached at fresh;grind
        simp only [base,rootAt,List.any_cons] at q k;grind
      · omega
    have use : L.available w s e.1 := by
      simp only [base,rootAt,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,enters] at t
      rcases t with (x|⟨q,m,u⟩)|⟨i,z,d⟩
      · exact .inl (.inl x)
      · exact .inl (.inr ⟨q,full q m,later q m,u⟩)
      · exact .inr ⟨i,z,later i.1 (y _ z),d⟩
    change L.Routed (addr L.vs s e::w) ∧ InRange (addr L.vs s e::w) (s::l)
    constructor
    · apply Routed.cons p <;> simp only [direction,time] <;>
        first | exact node | exact miss.1 | exact miss.2.1 | exact miss.2.2 | exact early | exact use
    · intro i k
      rcases List.mem_cons.mp k with rfl|b
      · rw [time];exact .head _
      · exact y _ b

end Layers
end Offline2087.Channel
