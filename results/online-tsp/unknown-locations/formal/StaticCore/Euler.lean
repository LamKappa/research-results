import StaticCore.EulerStep
namespace OnlineRTSP.Network
variable {V : Type} [DecidableEq V]

structure Trip (V : Type) where
  way : List V
  left : Graph V
  calls : Nat

def splice (u : V) (a b : Trip V) : Trip V :=
  ⟨b.way++u::a.way,b.left,a.calls+b.calls+1⟩

def trace : Nat → V → Graph V → Trip V
  | 0,_,l => ⟨[],l,1⟩
  | n+1,x,l =>
    match select x l with
    | none => ⟨[],l,1⟩
    | some (u,r) =>
      let a := trace n u r
      let b := trace n x a.left
      splice u a b

structure Recorded (x y : V) (g : Graph V) (z : Trip V) : Prop where
  finish : endpoint x z.way=y
  size : z.way.length + z.left.length = g.length
  sub : z.left ⊆ g
  calls : z.calls=2*z.way.length+1
  payment : ∀ f, symm f → sumOn g f = sumOn (moves x z.way) f+sumOn z.left f
  parity : even z.left
  spent : ∀ a ∈ x::z.way, ∀ e ∈ z.left, ¬incident e a
  original : ∀ i ∈ z.way, ∃ e ∈ g, incident e i
  support : ∀ e ∈ g, e ∈ z.left ∨ (e.1 ∈ x::z.way ∧ e.2 ∈ x::z.way)

theorem record_stop {x y : V} {g : Graph V} (p : parity g x y)
    (clear : ∀ e ∈ g, ¬incident e x) : Recorded x y g ⟨[],g,1⟩ := by
  have t := isolated_even x clear
  rw [p,endsOdd] at t
  have eq : x=y := by simpa using t
  subst y
  refine ⟨rfl,Nat.zero_add _,fun _ h => h,rfl,?_,?_,?_,by simp,fun _ m => .inl m⟩
  · intro f _
    exact (Rat.zero_add _).symm
  · intro v;rw [p,endsOdd];simp
  · intro a m
    obtain rfl := List.mem_singleton.mp m
    exact clear

theorem record_step {x u y : V} {e : Edge V} {g r : Graph V} {a b : Trip V}
    (join : endsAt e x u) (perm : g.Perm (e::r)) (first : Recorded u y r a)
    (later : Recorded x x a.left b) : Recorded x y g (splice u a b) := by
  have count := perm.length_eq
  rw [List.length_cons] at count
  have origin : a.left ⊆ g := fun _ t => perm.mem_iff.mpr (.tail _ (first.sub t))
  have past : b.left ⊆ g := fun _ t => origin (later.sub t)
  have left : (x::b.way) ⊆ (x::(splice u a b).way) := by
    intro v m
    simp only [splice,List.mem_cons,List.mem_append] at *
    grind
  have right : (u::a.way) ⊆ (x::(splice u a b).way) :=
    fun _ m => .tail _ (List.mem_append.mpr (.inr m))
  refine ⟨?_,?_,past,?_,?_,later.parity,?_,?_,?_⟩
  · simp only [splice,endpoint_join,endpoint,first.finish]
  · have p := first.size;have q := later.size
    simp only [splice,List.length_append,List.length_cons]
    omega
  · have p := first.calls;have q := later.calls
    simp only [splice,List.length_append,List.length_cons];omega
  · intro f s
    have bill : sumOn g f=f e+sumOn r f := sum_perm perm f
    change _ = sumOn (moves x (b.way ++ (u::a.way))) f + sumOn b.left f
    rw [bill,first.payment f s,later.payment f s,moves_join,later.finish,sum_append,end_cost s join]
    change _ = (sumOn (moves x b.way) f+(f (x,u)+sumOn (moves u a.way) f))+sumOn b.left f
    grind
  · intro v m j used
    rcases List.mem_cons.mp m with rfl|m
    · exact later.spent _ (.head _) j used
    rcases List.mem_append.mp m with t|t
    · exact later.spent _ (.tail _ t) j used
    · exact first.spent _ t j (later.sub used)
  · intro v m
    rcases List.mem_append.mp m with t|t
    · obtain ⟨j,k,n⟩ := later.original v t
      exact ⟨j,origin k,n⟩
    rcases List.mem_cons.mp t with rfl|t
    · exact ⟨e,perm.mem_iff.mpr (.head _),(touches_both join).2⟩
    obtain ⟨j,k,n⟩ := first.original v t
    exact ⟨j,perm.mem_iff.mpr (.tail _ k),n⟩
  · intro f m
    rcases List.mem_cons.mp (perm.mem_iff.mp m) with rfl|h
    · have x0 := left (List.mem_cons_self ..)
      have u0 := right (List.mem_cons_self ..)
      unfold endsAt at join
      right;grind
    rcases first.support f h with l|⟨a,b⟩
    · rcases later.support f l with m|⟨c,d⟩
      · exact .inl m
      · exact .inr ⟨left c,left d⟩
    · exact .inr ⟨right a,right b⟩

theorem runs_trace {x y : V} {g : Graph V} (p : parity g x y)
    {n : Nat} (room : g.length ≤ n) : Recorded x y g (trace n x g) := by
  induction n generalizing x y g with
  | zero =>
    have e : g=[] := List.length_eq_zero_iff.mp (by omega)
    subst g;exact record_stop p (by simp)
  | succ n ih =>
    rw [trace]
    cases s : select x g with
    | none => exact record_stop p (isolated s)
    | some item =>
      obtain ⟨u,r⟩ := item
      obtain ⟨e,m,h⟩ := selected s
      have l := h.length_eq;rw [List.length_cons] at l
      have a := ih (odd_step p h m) (by omega)
      have b := ih (even_loop x a.parity) (by have := a.size;omega)
      exact record_step m h a b

end OnlineRTSP.Network
