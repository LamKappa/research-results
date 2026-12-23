import Candidate.DependentChoices
namespace OnlineRTSP.Bit
open Stack 
variable {I J A B : Type} {N : I → Nat} {s y : I → Expr} {x : I → A} {k : I → Bool}

structure Listed (N : I→Nat) (s : I→Expr) (x : I→A) : Prop where
  hit : ∃ l : List A, ∀ i,x i∈l
  test : ∀ f : A→Bool, Ready N s (fun i => f (x i))

theorem Listed.pull (v : Listed N s x) (p : J→I) {z : J→Expr}
    (ctx : Ready (fun j => N (p j)) z (fun j => s (p j))) :
    Listed (fun j => N (p j)) z (fun j => x (p j)) := by
  obtain ⟨l,t⟩ := v.hit
  exact ⟨⟨l,fun _ => t _⟩,fun f => (v.test f).pull p ctx⟩

theorem Listed.pre (v : Listed N s x) (p : J→I) :
    Listed (fun j => N (p j)) (fun j => s (p j)) (fun j => x (p j)) :=
  v.pull p (PT.id ((v.test (fun _ => true)).input.reindex p))

theorem Listed.map (v : Listed N s x) (f : A→B) : Listed N s (fun i => f (x i)) := by
  obtain ⟨l,t⟩ := v.hit
  exact ⟨⟨l.map f,fun i => List.mem_map_of_mem (t i)⟩,fun g => v.test (g ∘ f)⟩

theorem Listed.same (v : Listed N s x) {x' : I→A} (h : ∀ i, x i=x' i) :
    Listed N s x' := by rw [←funext h];exact v

theorem Listed.fixed (v : Listed N s x) (a : A) {J : Type} (p : J→I)
    (eq : ∀ j,x (p j)=a) (f : A→Bool) :
    Ready (fun j => N (p j)) (fun j => s (p j)) (fun _ => f a) :=
  ((v.test f).reindex p).same (fun j => by rw [eq])

theorem Listed.byValue (v : Listed N s x)
    (each : ∀ {J : Type} (p : J→I) (a : A), (∀ j,x (p j)=a) →
      PT (fun j => N (p j)) (fun j => s (p j)) (fun j => y (p j))) :
    PT N s y := by
  classical
  obtain ⟨l,t⟩ := v.hit
  suffices w : ∀ {J : Type} (p : J→I), (∀ j,x (p j)∈l) →
      PT (fun j => N (p j)) (fun j => s (p j)) (fun j => y (p j)) from w id t
  clear t
  induction l with
  | nil =>
    intro J p e
    exact (PT.const ((v.test (fun _ => true)).input.reindex p) .tip).same
      (fun j => False.elim (List.not_mem_nil (e j)))
  | cons a l ih =>
    intro J p e
    let g := fun b : A => decide (b=a)
    apply PT.ite (b:=fun j => g (x (p j))) ((v.test g).reindex p)
    · exact ih (fun j : {v // g (x (p v))=false} => p j.val)
        (fun j => (List.mem_cons.mp (e j.val)).resolve_left (of_decide_eq_false j.property))
    · exact each (fun j : {v // g (x (p v))=true} => p j.val) a (fun j => of_decide_eq_true j.property)

theorem Listed.read [Codec B] (v : Listed N s x) (f : A→B) :
    Ready N s (fun i => f (x i)) := by
  apply v.byValue
  intro J p a e
  exact PT.same (PT.const ((v.test (fun _ => true)).input.reindex p) (encode (f a)))
    (fun j => congrArg (fun u => encode (f u)) (e j).symm)

end OnlineRTSP.Bit

