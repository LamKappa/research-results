import RP.SF167.TimeStaple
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

open R67.Net.Band R67.Net.Collection
variable {u v : ∀ i,V i} {ptr : ∀ i,V i × V i}
    {cl : ∀ i,Desk.Claim (V i) (E i)} {cl' : ∀ i,Desk.Claim (V i) (E i)}
    {f : ∀ i,Desk.Sheet (V i) (E i)}
    {bs : ∀ i,List (Finset (V i) × Finset (V i))}
    {desk : ∀ i,Desk.Printed (V i) (E i)}
    {l : ∀ i,List (V i × V i)} {tr : ∀ i,V i → V i → Desk.Note (V i) ℚ}

namespace Given
variable (hg : Given m x g) (hn : Ready m x N) (hp : Ready m x p)
    (hs : Ready m x S) (hh : Ready m x H) (hq : Ready m x q)
include hg hp hs hq

omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem arcAt :
    Ready m x (fun i => Desk.arcAt (q i) (p i) (S i)) := by
  have hm := (Ready.fixed m x (200000000:ℚ)).mul (hs.highest (hp.function hg.points))
  exact hg.points.square hg.points _ fun r _ _ ha hb =>
    ((hq.via r).cell (hg.points.via r) (hg.points.via r) ha hb).add (hm.via r)

include hn hh

theorem offerPrices (n : ℕ) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => planPrices (g i) (N i) (Desk.arcAt (q i) (p i) (S i)) (p i)
      (H i) (a i) (b i) n) := by
  have hτ := hg.plans hn (hg.arcAt hp hs hq) ha.singleton n
  have ht := hτ.keep (fun i z => b i ∈ z.1) (fun r _ hv _ => (hb.via r).setMem hv.proj1)
  exact ht.image _ (fun r _ hz _ =>
    (hg.via r).credit (hz.proj1.inter (hh.via r)) (hp.via r) hz.proj2)

theorem draftPrices (n : ℕ) :
    Ready m x (fun i => Desk.draftPrices (g i) (N i) (p i) (S i) (H i) (q i) n) := by
  apply hg.points.square hg.points
  intro J j y r a b ha hb
  have h := hg.via r
  have ht := h.offerPrices (hn.via r) (hp.via r) (hs.via r) (hh.via r) (hq.via r) n ha hb
  exact (((hq.via r).cell h.points h.points ha hb).insert ht).minimum fun _ => insert_nonempty ..

theorem fitting (n : ℕ) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Desk.fittingPlans (g i) (N i) (p i) (S i) (H i) (q i)
      n (a i) (b i)) := by
  have hu := hg.scripts hn (hg.arcAt hp hs hq) ha.singleton n
  have hv := (hg.draftPrices hn hp hs hh hq n).cell hg.points hg.points ha hb
  exact hu.keep _ fun r _ ht _ =>
    ((hb.via r).setMem ht.proj1.proj1).and
      (((hg.via r).credit (ht.proj1.proj1.inter (hh.via r)) (hp.via r)
        ht.proj1.proj2).eq (hv.via r))

set_option maxHeartbeats 800000 in
theorem draft (hf : Ready m x f) (n : ℕ) :
    Ready m x (fun i => Desk.draft (g i) (N i) (p i) (S i) (H i) (q i) (f i) n) := by
  let R := fun i a b => match (Desk.fittingPlans (g i) (N i) (p i) (S i)
    (H i) (q i) n a b).serial.head? with
    | none => f i a b
    | some z =>
      Desk.accept (Desk.weave (g i) (p i) (f i) {a} (Desk.nil _ _) z.2) (z.1.1 ∩ H i)
  have he : Ready m x R := by
    apply hg.points.square hg.points
    intro J j y r a b ha hb
    have h := hg.via r
    have hz := h.fitting (hn.via r) (hp.via r) (hs.via r) (hh.via r) (hq.via r) n ha hb
    apply hz.serial.headOpt.byOption
    · exact fun u ht => (((hf.via r).cell h.points h.points ha hb).via u).change
        fun i => by dsimp only [R];rw [ht]
    intro K k t u z hv ht
    have h' := hg.via (r.comp u)
    have hu := h'.weave (hp.via (r.comp u)) (hf.via (r.comp u)) (ha.singleton.via u)
      (Ready.noPaper ..) hv.proj2
    exact (hu.extraPaper (hv.proj1.proj1.inter (hh.via (r.comp u)))).change
      fun i => by dsimp only [R];rw [ht]
  apply he.change
  intro i
  rw [Desk.draft,Desk.square_eq (by simp)]
  funext a b
  dsimp only [R]
  cases (Desk.fittingPlans (g i) (N i) (p i) (S i) (H i) (q i) n a b).serial.head? <;> rfl

omit hq in
theorem brief (hd : Ready m x desk) (k : ℕ) :
    Ready m x (fun i => Desk.brief (g i) (N i) (p i) (S i) (H i) k (desk i)) :=
  hg.checkDesk hn hp (hg.draftPrices hn hp hs hh hd.printFields.proj1 (2*(3*k)+1))
    (hg.draft hn hp hs hh hd.printFields.proj1 hd.printFields.proj2.proj1 (2*(3*k)+1))
end Given
end Tempo
