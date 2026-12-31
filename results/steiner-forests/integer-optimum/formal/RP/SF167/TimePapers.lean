import RP.SF167.TimeGains
namespace Tempo.Flight
open R67 R67.Net R67.Net.Band R67.Net.Band.Desk Finset
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [QCode V] [QCode E] [Fintype V]
    {g : Net V E D} {P F N : Finset E} {S A L H : Finset V}
    {d : Chart} {m : Scale} {p : V → ℚ} {a b : V} {k n : ℕ}
    {q : V → V → ℚ} {f : Sheet V E} {st : Printed V E} {z : Finset V × Finset V}
    {l : List (Finset V × Finset V)}
noncomputable section
open scoped Classical

def glue (g : Net V E D) (p : V → ℚ) (f : Sheet V E)
    (e : V × V) (u : Finset V × Claim V E) :=
  (insert e.2 u.1,Desk.attach g p u.1 u.2 e.1 e.2 (f e.1 e.2))

theorem glued (g : Net V E D) (p : V → ℚ) (f : Sheet V E) (A : Finset V)
    (u : Claim V E) (l : List (V × V)) :
    (l.reverse.foldr (glue g p f) (A,u)).2 = weave g p f A u l := by
  induction l generalizing A u with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨a,b⟩ := z
    rw [List.reverse_cons,List.foldr_append, List.foldr_cons,List.foldr_nil,glue,ih,weave]
end
end Tempo.Flight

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


instance claimCode {V E : Type} [QCode V] [QCode E] : QCode (Desk.Claim V E) where
  word z := word (z.items,z.names)
  sep := by
    intro a b h
    have he := QCode.sep h
    cases a;cases b;simp_all

omit [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] in
theorem Ready.paper (hf : Ready m x F) (hs : Ready m x S) :
    Ready m x (fun i => (⟨F i,S i⟩ : Desk.Claim (V i) (E i))) := hf.zip hs
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → Fintype (V i)] [(i : I) → Fintype (E i)] in
theorem Ready.terms (hc : Ready m x cl) : Ready m x (fun i => ((cl i).items,(cl i).names)) := hc
theorem Ready.noPaper (m : Scale) (x : I → Word)
    (V E : I → Type) [∀ i,QCode (V i)] [∀ i,QCode (E i)] :
    Ready m x (fun i => Desk.nil (V i) (E i)) :=
  (Ready.vac m x E).paper (Ready.vac m x V)
omit [(i : I) → DecidableEq (E i)] [(i : I) → Fintype (V i)] [(i : I) → Fintype (E i)] in
theorem Ready.extraPaper (hc : Ready m x cl) (hs : Ready m x S) :
    Ready m x (fun i => Desk.accept (cl i) (S i)) :=
  hc.terms.proj1.paper (hc.terms.proj2.union hs)

namespace Given
variable (hg : Given m x g)
include hg

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem anyPaper : Capped m x (fun i (_ : Desk.Claim (V i) (E i)) => True) :=
  ((Capped.field hg.edges).pair (Capped.field hg.points)).ofCode
    (f:=fun _ v => (v.items,v.names)) (fun _ _ => rfl) (fun _ _ _ => ⟨trivial,trivial⟩)
omit [(i : I) → DecidableEq (D i)] in
theorem trimmed (hc : Ready m x cl) :
    Ready m x (fun i => Desk.shrink (g i) (cl i)) :=
  (hg.keep hc.terms.proj1.serial).toSet.paper hc.terms.proj2
omit [(i : I) → DecidableEq (D i)] in
omit [(i : I) → DecidableEq (E i)] in
theorem paperPrice (hp : Ready m x p) (hc : Ready m x cl) :
    Ready m x (fun i => Desk.debit (g i) (p i) (cl i)) :=
  hg.credit hc.terms.proj2 hp (hg.bill hc.terms.proj1)

omit [(i : I) → DecidableEq (D i)] in
theorem part (hp : Ready m x p) (ha : Ready m x A) (hv : Ready m x v)
    (hc : Ready m x cl) (hu : Ready m x u) :
    Ready m x (fun i => Desk.part (g i) (p i) (A i) (v i) (cl i) (u i)) :=
  let hs := hc.terms.proj2.diff ha
  let ht := hg.pinTree hc.terms.proj1 (hg.prize hs hp) hv hu
  ht.paper ((hg.block ht hv).inter hs)

omit [(i : I) → DecidableEq (D i)] in
theorem side (hp : Ready m x p) (ha : Ready m x A)
    (hu : Ready m x u) (hv : Ready m x v) (hc : Ready m x cl) :
    Ready m x (fun i => Desk.side (g i) (p i) (A i) (u i) (v i) (cl i)) := by
  have hs : Ready m x (fun i => Desk.candidates (g i) (A i) (v i) (cl i)) :=
    ha.keep _ fun r _ h _ => (hg.via r).walk (hc.terms.proj1.via r) h (hv.via r)
  apply hg.part hp ha hv hc
  apply hs.serial.cheapest _ hu
  intro J j y r _ hz
  have h := hg.via r
  exact h.paperPrice (hp.via r) (h.part (hp.via r) (ha.via r) (hv.via r) (hc.via r) hz)

omit [(i : I) → DecidableEq (D i)] in
theorem addPaper (hp : Ready m x p) (ha : Ready m x A) (hc : Ready m x cl)
    (hu : Ready m x u) (hv : Ready m x v) (hr : Ready m x cl') :
    Ready m x (fun i => Desk.attach (g i) (p i) (A i) (cl i) (u i) (v i) (cl' i)) :=
  let e := (hg.side hp (ha.union hc.terms.proj2) hu hv hr).terms
  (hc.terms.proj1.union e.proj1).paper (hc.terms.proj2.union e.proj2)
end Given
end Tempo
