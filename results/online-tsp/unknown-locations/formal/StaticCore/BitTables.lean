import StaticCore.DependentLoop
import StaticCore.Stored
namespace OnlineRTSP.Bit
open Stack Stored

variable {I J : Type} {n : I → Nat} {s : I → Expr} {A B C : I → Type}
    [ca : ∀ i, Codec (A i)] [cb : ∀ i, Codec (B i)] [cc : ∀ i, Codec (C i)]

def Apply (n : I → Nat) (s : I → Expr) (f : ∀ i, A i → B i) :=
  ∀ ⦃J : Type⦄ ⦃z : J → Expr⦄ (p : J → I) (a : ∀ j, A (p j)),
    Ready (fun j => n (p j)) z (fun j => s (p j)) →
    Calc (fun j => n (p j)) z a → Calc (fun j => n (p j)) z (fun j => f (p j) (a j))

variable {f : ∀ i, A i → B i} {x : ∀ i, A i}
    {l : ∀ i, List (A i)}

theorem Apply.pull (u : Apply n s f) (p : J → I) {z : J → Expr}
    (ctx : Ready (fun j => n (p j)) z (fun j => s (p j))) :
    Apply (fun j => n (p j)) z (fun j => f (p j)) :=
  fun ⦃_ _⦄ k a q h => u (fun t => p (k t)) a (ctx.pull k q) h

theorem Apply.atArg (u : Apply n s f) (a : Calc n s x) :
    Calc n s (fun i => f i (x i)) := u id x (PT.id a.input) a

theorem Calc.save (h : Calc n s l) (u : Apply n s f) :
    Calc n s (fun i => Stored.save (l i) (f i)) :=
  h.map (fun i a => (a,f i a)) (fun a ctx => a.pair (u Visit.i (fun j => j.a) ctx a))

theorem Calc.vector (h : Calc n s l) (u : Apply n s f) :
    Calc n s (fun i => (l i).map (f i)) :=
  h.map f (fun a ctx => u Visit.i (fun j => j.a) ctx a)

theorem Calc.constant {a : ∀ i, B i} (h : Calc n s a) : Apply n s (fun i (_ : A i) => a i) :=
  fun ⦃_ _⦄ p _ q _ => h.pull p q

theorem lookup_list {A B : Type} [DecidableEq A] (l : Table A B) (a : A) (v : B) :
    (((l.filter (fun t => decide (a=t.1))).map Prod.snd).headD v)=lookup v l a := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rcases t with ⟨i,b⟩
    rw [lookup,List.filter_cons]
    simp only [decide_eq_true_eq]
    split
    · rfl
    · exact ih

variable [eqA : ∀ i, DecidableEq (A i)] [faith : ∀ i, Faithful (A i)]

theorem Calc.lookup {q : ∀ i, Table (A i) (B i)} {a : ∀ i, B i}
    (h : Calc n s q) (v : Calc n s a) (p : Calc n s x) :
    Calc n s (fun i => Stored.lookup (a i) (q i) (x i)) := by
  have t := h.filter (fun i j => decide (x i=j.1)) (fun e ctx => (p.pull Visit.i ctx).eq e.fst)
  have r := t.map (fun _ => Prod.snd) (fun m _ => m.snd)
  exact (r.headD v).same (fun _ => lookup_list ..)

theorem Calc.table {q : ∀ i, Table (A i) (B i)} {a : ∀ i, B i}
    (h : Calc n s q) (v : Calc n s a) : Apply n s (fun i => Stored.lookup (a i) (q i)) :=
  fun ⦃_ _⦄ p _ ctx x => (h.pull p ctx).lookup (v.pull p ctx) x

theorem Calc.saved {a : ∀ i, B i} (h : Calc n s (fun i => Stored.save (l i) (f i)))
    (v : Calc n s a) (all : ∀ i j, j ∈ l i) : Apply n s f := by
  have g := h.table v
  have e : (fun i => Stored.lookup (a i) (Stored.save (l i) (f i)))=f :=
    funext fun i => exact_table (all i) (a i) (f i)
  rw [e] at g;exact g


end OnlineRTSP.Bit
