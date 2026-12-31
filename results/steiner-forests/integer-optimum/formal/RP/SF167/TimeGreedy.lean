import RP.SF167.TimeResource
namespace Tempo
open R67 R67.Split Finset QCode

section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
def fresh (f : α → β) (x : α) (s : Finset α) :=
  if f x ∈ s.image f then s else insert x s

theorem one_rep (f : α → β) (l : List α) (s : Finset α) :
    l.foldr (fresh f) s=Calc.greedy f l s := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Calc.greedy,List.foldr_cons,ih];rfl
end

variable {I : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {m : Scale} {x : I → Word}
    {d : I → Chart} {n : I → ℕ}
    {l : ∀ i,List (A i)} {f : ∀ i,A i → B i} {s : ∀ i,Finset (A i)}

theorem Capped.covers (hd : Small (fun i => m.size (x i)) (fun i => (d i).bits))
    (hn : Small (fun i => m.size (x i)) n) :
    Capped m x (fun i (v : ℚ) => (d i).covers m (n i) v) := by
  let c := fun i => (d i).grow (n i)
  have hu : Small (fun i => m.size (x i)) (fun i => (c i).bits) :=
    hd.add ((Small.const _ 2).mul hn)
  apply (Capped.chart hu).shrink
  intro i v h
  have he : ((d i).grow 0).covers m (n i) v := by
    simpa only [Chart.grow,Chart.covers,pow_zero,mul_one,mul_zero,add_zero] using h
  exact he.exportTo (Nat.zero_add _).le

theorem Ready.numbers {w : I → List ℚ} (hw : Ready m x w) :
    ∃ d : I → Chart,Small (fun i => m.size (x i)) (fun i => (d i).bits) ∧
     ∀ i q,q ∈ w i → (d i).accepts m q := by
  choose c he h using (fun i => Chart.common m (word (w i)))
  exact ⟨c,hw.space.mono he,fun i q hq => h i _ (Chart.unwrap_item
    (a:=q) hq List.mem_cons_self)⟩

theorem Ready.rates [∀ i,Fintype (A i)] {p : ∀ i,A i → ℚ} (hp : Ready m x p) :
    ∃ d : I → Chart,Small (fun i => m.size (x i)) (fun i => (d i).bits) ∧
     ∀ i a,(d i).accepts m (p i a) := by
  choose c he h using (fun i => Chart.for_table m (p i))
  exact ⟨c,hp.space.mono he,h⟩

theorem Ready.greedy [∀ i,DecidableEq (A i)] [∀ i,DecidableEq (B i)] [∀ i,Fintype (A i)]
    (hu : Ready m x (fun i => (univ : Finset (A i))))
    (hf : CanCall m x f) (hl : Ready m x l) (hs : Ready m x s) :
    Ready m x (fun i => Calc.greedy (f i) (l i) (s i)) := by
  have ht := (Capped.field hu).tame (l:=l) (f:=fun i => fresh (f i)) (v:=s)
    (fun _ _ _ => trivial)
  refine (hl.induct hs ht ?_).change fun _ => one_rep ..
  intro J j y r a b ha hb _
  have he := hb.mapSet (fun i => f (j i)) fun z _ hz => hf (r.comp z) _ hz
  exact ((hf r a ha).setMem he).ite hb (ha.insert hb)
end Tempo

namespace Tempo
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}

variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}

open R67.Net R67.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}

namespace Given
variable (hg : Given m x g)
include hg

omit [(i : I) → DecidableEq (D i)] in
theorem pending (hp : Ready m x P) (ha : Ready m x a) :
    Judge m x (fun i => (g i).pending (P i) (a i)) := by
  have hh : Judge m x (fun i => ∃ b ∈ (univ:Finset (V i)),
      (g i).openPair (P i) (a i) b) := by
    apply hg.points.anyOf
    intro J j y r b hb _
    refine ((hg.via r).walk (hp.via r) (ha.via r) hb).neg.and ?_
    have ht := (hg.names.via r).anyOf (fun i d => (g (j i)).ask d=(a (j i),b i)
      ∨ (g (j i)).ask d=(b i,a (j i))) (fun ⦃_ _ _⦄ u _ hd _ =>
        let e := hg.ask (r.comp u) _ hd
        (e.eq (((ha.via r).zip hb).via u)).or (e.eq ((hb.zip (ha.via r)).via u)))
    exact ht.iff fun _ => by simp
  exact hh.iff fun _ => by simp [Net.pending]

omit [(i : I) → DecidableEq (D i)] in
theorem leaders (hp : Ready m x P) (hb : Ready m x B) :
    Ready m x (fun i => Track.representatives (g i) (P i) (B i)) :=
  hg.points.greedy (fun ⦃_ _ _⦄ r _ ha => (hg.via r).block (hp.via r) ha)
    (hg.points.keep _ fun r _ ha _ => (hg.via r).pending (hp.via r) ha).serial hb

end Given
end Tempo
