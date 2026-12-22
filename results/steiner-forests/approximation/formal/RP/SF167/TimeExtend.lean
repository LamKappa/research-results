import RP.SF167.TimeDraft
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
variable (hg : Given m x g)
include hg

omit [(i : I) → DecidableEq (D i)] in
theorem recover (hp : Ready m x p) (hq : Ready m x q) (hf : Ready m x f)
    (ht : Ready m x tr) :
    Ready m x (fun i => Desk.recover (g i) (p i) (q i) (f i) (tr i)) := by
  let U := fun i a b => if q i a b ≤ (tr i a b).fee then f i a b
    else Desk.weave (g i) (p i) (f i) {a} (Desk.nil _ _) (tr i a b).trace
  have hu : Ready m x U := by
    apply hg.points.square hg.points
    intro J j y r a b ha hb
    have h := hg.via r
    have hv := h.points
    have hx := (ht.via r).cell hv hv ha hb
    have he := ((hq.via r).cell hv hv ha hb).ratLe hx.fees
    exact he.ite ((hf.via r).cell hv hv ha hb)
      (h.weave (hp.via r) (hf.via r) ha.singleton (Ready.noPaper ..) hx.traces)
  exact hu.change fun _ => by rw [Desk.recover,Desk.square_eq (by simp)]

omit [(i : I) → DecidableEq (D i)] in
theorem extend (hn : Ready m x N) (hp : Ready m x p) (hs : Ready m x S)
    (hd : Ready m x desk) :
    Ready m x (fun i => Desk.extend (g i) (N i) (p i) (S i) (desk i)) := by
  have hq := hd.printFields.proj1
  have ht := hg.routes hn (hg.arcAt hp hs hq)
  apply hg.checkDesk hn hp _ (hg.recover hp hq hd.printFields.proj2.proj1 ht)
  apply hg.points.square hg.points
  intro J j y r a b ha hb
  have h := hg.points.via r
  exact ((hq.via r).cell h h ha hb).ratMin ((ht.via r).cell h h ha hb).fees

theorem push (hn : Ready m x N) (hp : Ready m x p) (hs : Ready m x S)
    (hh : Ready m x H) (k : ℕ) (hd : Ready m x desk) :
    Ready m x (fun i => Desk.push (g i) (N i) (p i) (S i) (H i) k (desk i)) := by
  have he := hg.brief hn hp hs hh hd k
  exact (hd.printFields.proj2.proj2.eq (Ready.vac ..)).ite
    ((he.printFields.proj2.proj2.eq (Ready.vac ..)).ite (hg.extend hn hp (hs.union hh) he) he) hd
end Given
end Tempo
