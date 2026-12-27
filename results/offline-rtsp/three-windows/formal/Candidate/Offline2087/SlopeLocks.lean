import Candidate.Offline2087.SlopeRun
namespace Offline2087.Parametric
open OnlineRTSP OnlineRTSP.Network Growth Quota

/-- A common linear form at an arbitrary pair of parameters. We only
need the coefficient bound, so all edge names may be used. -/
def Link {V : Type} (b : Scene V) (x y : Rat) (k : Nat) (a c : Rat) :=
  b.test.Twin x y b.test.l (k+1) (4*b.span k) a c
def Short {V : Type} (b : Scene V) (x y a c : Rat) :=
  ∃ n, b.test.Twin x y b.test.l n b.test.B a c

inductive Lock {V : Type} (b : Scene V) (x y : Rat) : List Rat → List Rat → Prop
  | nil : Lock b x y [] []
  | more {l r : List Rat} {u v : Rat} (value : Short b x y u v)
      (tail : bit u=bit v → Lock b x y l r) : Lock b x y (u::l) (v::r)

variable {V A : Type} {b : Scene V} {x y a c : Rat} {k : Nat} {l r u v : List Rat}
theorem Lock.split (h : Lock b x y l r) (e : signs (l++u)=signs (r++v)) :
    signs l=signs r ∧ signs u=signs v := by
  induction h with
  | nil => exact ⟨rfl,e⟩
  | more q p ih =>
    simp only [signs,List.cons_append,List.map_cons,List.cons.injEq] at e
    obtain ⟨a,b⟩ := ih e.1 e.2
    exact ⟨join_bits e.1 a,b⟩

theorem Lock.append (h : Lock b x y l r) (p : signs l=signs r → Lock b x y u v) :
    Lock b x y (l++u) (r++v) := by
  induction h with
  | nil => exact p rfl
  | more q f ih =>
    rw [List.cons_append,List.cons_append]
    exact .more q (fun e => ih e (fun y => p (join_bits e y)))

theorem Lock.pin (h : Lock b x y l r) (q : first l r=some (a,c)) : Short b x y a c := by
  induction h with
  | nil => contradiction
  | more v f ih =>
    rw [first] at q
    split at q
    · next t => exact ih t q
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj q);exact v

theorem Lock.fixed (h : Lock b x y l r) (u : Gap b.test.height x y) (v : Gap b.test.height y x) :
    signs l=signs r := by
  induction h with
  | nil => rfl
  | @more p q f g value h ih =>
    obtain ⟨n,r⟩ := value
    have rev : b.test.Twin y x b.test.l n b.test.B g f := by
      obtain ⟨a,t,e,z,w⟩ := r;exact ⟨a,t,e,w,z⟩
    have a := r.le_zero u (Nat.le_refl _)
    have c := rev.le_zero v (Nat.le_refl _)
    have e : bit f=bit g := by unfold bit;grind
    exact join_bits e (ih e)

inductive Tagged (b : Scene V) (x y : Rat) (k : Nat) :
    List (Test A) → List (Test A) → Prop
  | nil : Tagged b x y k [] []
  | push (i : A) {a c : Rat} {l r : List (Test A)} (h : Link b x y k a c)
      (rest : Tagged b x y k l r) :
      Tagged b x y k ((i,a)::l) ((i,c)::r)

theorem Tagged.append {s t u v : List (Test A)} (h : Tagged b x y k s t)
    (a : Tagged b x y k u v) :
    Tagged b x y k (s++u) (t++v) := by
  induction h with
  | nil => exact a
  | push i h _ ih => exact .push i h ih

theorem Tagged.collect {B : Type} (l : List B) (f : B → A) (w z : B → Rat)
    (q : ∀ i∈l, Link b x y k (w i) (z i)) :
    Tagged b x y k (l.map (fun i => (f i,w i))) (l.map (fun i => (f i,z i))) := by
  induction l with
  | nil => exact .nil
  | cons v l ih => exact .push _ (q v (.head _)) (ih (fun i m => q i (.tail _ m)))

def similar (b : Scene V) (x y : Rat) (k : Nat) (a c : Test A) :=
  a.1=c.1 ∧ Link b x y k a.2 c.2

theorem Tagged.prefix_tests (p : 16*b.span k≤b.test.B)
    {s t : List (Test A)} (h : Tagged b x y k s t) {u v : Test A}
    (m : similar b x y k u v) :
    Lock b x y (differences u s) (differences v t) ∧
    (signs (differences u s)=signs (differences v t) →
      similar b x y k (cheapest Prod.snd u s) (cheapest Prod.snd v t)) := by
  induction h generalizing u v with
  | nil => exact ⟨.nil,fun _ => m⟩
  | @push i a c l r h t ih =>
    have carry (e : bit (u.2-a)=bit (v.2-c)) :
        similar b x y k (compareNext u (i,a)) (compareNext v (i,c)) := by
      unfold bit at e
      by_cases w : u.2≤a
      · have z : v.2≤c := by grind
        simp only [compareNext,w,z,ite_true];exact m
      · have z : ¬v.2≤c := by grind
        simp only [compareNext,w,z,ite_false];exact ⟨rfl,h⟩
    have value : Short b x y (u.2-a) (v.2-c) :=
      ⟨_,Growth.Test.Twin.relax (Growth.Test.Twin.sub m.2 h) (by omega)⟩
    simp only [differences,cheapest]
    exact ⟨.more value (fun e => (ih (carry e)).1),
      fun e => (ih (carry (List.cons.inj e).1)).2 (List.cons.inj e).2⟩

theorem Tagged.select (p : 16*b.span k≤b.test.B)
    {s t : List (Instance.Event V)} (h : Tagged b x y k s t) :
    Lock b x y (tournament s) (tournament t) ∧
    (signs (tournament s)=signs (tournament t) →
      similar b x y k (Instance.choose s) (Instance.choose t)) := by
  cases h with
  | nil => exact ⟨.nil,fun _ => ⟨rfl,Growth.Test.Twin.zero ..⟩⟩
  | push i a v => exact v.prefix_tests p ⟨rfl,a⟩

end Offline2087.Parametric
