import StaticCore.DependentList
namespace OnlineRTSP.Bit
open Stack

variable {I : Type} {n : I → Nat} {s : I → Expr} {A B : I → Type}
    [ca : ∀ i, Codec (A i)] [cb : ∀ i, Codec (B i)]
    {l : ∀ i, List (A i)}

theorem Calc.scan (h : Calc n s l) (f : ∀ i, List (A i) → B i)
    (init : Calc n s (fun i => f i []))
    (size : Bounded (fun j : Visit l => n j.i) (fun j => width (f j.i j.prev)))
    (go : ∀ {z : Visit l → Expr},
      Calc (fun j => n j.i) z (fun j => j.a) →
      Calc (fun j => n j.i) z (fun j => f j.i j.prev) →
      Ready (fun j => n j.i) z (fun j => s j.i) →
      Calc (fun j => n j.i) z (fun j => f j.i (j.prev++[j.a]))) :
    Calc n s (fun i => f i (l i)) := by
  let F := fun i x => encode (f i x)
  change Ready n s (fun i => F i (l i))
  exact h.asDisplay.scan F init size (fun a old ctx => go a old ctx)

theorem Unary.walk {u bound : I → Nat} (fuel : Unary n s u) (f : ∀ i, Nat → A i)
    (init : Calc n s (fun i => f i 0)) (b : Bounded n bound)
    (size : ∀ i k, k ≤ u i → width (f i k) ≤ bound i)
    (go : ∀ {J : Type} {z : J → Expr} (p : J → I) (k : J → Nat),
       (∀ j, k j < u (p j)) →
       Ready (fun j => n (p j)) z (fun j => s (p j)) →
       Ready (fun j => n (p j)) z k →
       Calc (fun j => n (p j)) z (fun j => f (p j) (k j)) →
       Calc (fun j => n (p j)) z (fun j => f (p j) (k j+1))) :
    Calc n s (fun i => f i (u i)) := by
  let l := fun i => List.replicate (u i) ()
  let F := fun i (v : List Unit) => (v.length,f i v.length)
  have lim (v : Visit l) : v.prev.length<u v.i := by
    have h := congrArg List.length v.eq
    simp only [l,List.length_replicate,List.length_append,List.length_cons] at h
    omega
  have wide : Bounded (fun j : Visit l => n j.i) (fun j => width (F j.i j.prev)) := by
    have m := ((((Bounded.const _ 4).times fuel.bound).plus (Bounded.const _ 5)).plus b).plus
      (Bounded.const _ 1)
    apply (m.reindex Visit.i).le
    intro j;rw [show F j.i j.prev=(j.prev.length,f j.i j.prev.length) by rfl,width_pair]
    have := lim j;have := width_small j.prev.length;have := size j.i j.prev.length (by omega);omega
  have out : Calc n s (fun i => F i (l i)) := by
    apply (fuel.asList.calc).scan F ((fuel.value.const 0).calc.pair init) wide
    intro z _ a ctx
    have t := a.fst.use
    have q := go (z:=z) Visit.i (fun j => j.prev.length) lim ctx t a.snd
    exact ((t.add (t.const 1)).calc.pair q).same (fun j => by simp [F])
  exact out.snd.same (fun i => by simp [F,l])

theorem Unary.loop {u bound : I → Nat} (fuel : Unary n s u) {f : ∀ i, A i → A i}
    {a : ∀ i, A i} (init : Calc n s a) (b : Bounded n bound)
    (size : ∀ i k, k ≤ u i → width (repeatN (f i) (a i) k) ≤ bound i)
    (go : ∀ {J : Type} {z : J → Expr} (p : J → I) (k : J → Nat),
       (∀ j, k j < u (p j)) →
       Ready (fun j => n (p j)) z (fun j => s (p j)) →
       Calc (fun j => n (p j)) z (fun j => repeatN (f (p j)) (a (p j)) (k j)) →
       Calc (fun j => n (p j)) z (fun j => f (p j) (repeatN (f (p j)) (a (p j)) (k j)))) :
    Calc n s (fun i => repeatN (f i) (a i) (u i)) :=
  fuel.walk (fun i => repeatN (f i) (a i)) init b size (fun p k h ctx _ v => go p k h ctx v)

theorem Calc.byCase {u : I → Bool} {a : ∀ i, A i} (h : Ready n s u)
    (no : Calc (fun j : {i // u i=false} => n j.val) (fun j => s j.val) (fun j => a j.val))
    (yes : Calc (fun j : {i // u i=true} => n j.val) (fun j => s j.val) (fun j => a j.val)) :
    Calc n s a := PT.ite (b:=u) h no yes

theorem Calc.option {v : ∀ i, Option (A i)} (h : Calc n s v)
    (g : ∀ i, Option (A i) → B i) (nil : Calc n s (fun i => g i none))
    (someVal : ∀ {J : Type} {z : J → Expr} (p : J → I) (x : ∀ j, A (p j)),
      (∀ j, v (p j)=Option.some (x j)) →
      Ready (fun j => n (p j)) z (fun j => s (p j)) →
      Calc (fun j => n (p j)) z x →
      Calc (fun j => n (p j)) z (fun j => g (p j) (Option.some (x j)))) :
    Calc n s (fun i => g i (v i)) := by
  apply Calc.byCase h.isSome
  · apply (nil.pre Subtype.val).same
    intro j;have e := j.property
    cases k : v j.val <;> first | rfl | simp [k] at e
  · let D := {i // (v i).isSome = true}
    let x := fun j : D => (v j.val).get j.property
    have e (j : D) : v j.val=Option.some (x j) := (Option.some_get j.property).symm
    have a : Calc (fun j : D => n j.val) (fun j => s j.val) x := by
      apply Calc.unwrap
      exact (h.pre Subtype.val).same e
    have ctx : Ready (fun j : D => n j.val) (fun j => s j.val) (fun j => s j.val) :=
      PT.id (h.input.reindex Subtype.val)
    exact (someVal Subtype.val x e ctx a).same (fun j => by rw [←e])

end OnlineRTSP.Bit
