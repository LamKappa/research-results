import RP.SF167.TimeWindowPick
import RP.SF167.SlimPath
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
open R67.Parcel R67.Parcel.Dispatch R67.Net.Band
variable {T : I → Type} [∀ i,QCode (T i)] [∀ i,DecidableEq (T i)]
    {f : ∀ i,T i → Pouch (D i)}
    {Y U : ∀ i,T i → ℚ} {q : ∀ i,V i → V i → ℚ}
    {M L B : ∀ i,Finset (T i)} {i₀ : ∀ i,T i}
    {r c t : I → ℚ}
open R67.Net Bucket

open Road
variable {bs : ∀ i, Boxes (T i)} {Z : ∀ i,Finset (V i × V i)} {v : ∀ i,V i × V i}
    {keyOf : ∀ i,Bucket.key (M i)} {opt : ∀ i,Option (Bucket.key (M i))}

open R67.Net.Band.Desk
namespace Given
variable (hg : Given m x g)
include hg

omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem pathEdge (hp : Ready m x P) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => rawEdge (g i) (P i) (a i) (b i)) := by
  have hu := (hg.base hp).cell hg.points hg.points ha hb
  have hf : Ready m x (fun i => fitting (g i) (P i) (a i) (b i)) :=
    hp.keep _ fun r e he _ =>
      ((hg.via r).connection he (ha.via r) (hb.via r)).and ((hg.cost r e he).eq (hu.via r))
  apply hf.serial.headOpt.byOption
  · exact fun r he => (hp.via r).change fun i => by rw [rawEdge,hg.codeE,he]
  exact fun r _ he hz => he.singleton.change fun i => by rw [rawEdge,hg.codeE,hz]

omit [(i : I) → DecidableEq (D i)] in
theorem pathList (hp : Ready m x P) {l : ∀ i,List (V i × V i)} (hl : Ready m x l) :
    Ready m x (fun i => rawList (g i) (P i) (l i)) := by
  let f := fun i (a : V i × V i) (b : Finset (E i)) => rawEdge (g i) (P i) a.1 a.2 ∪ b
  have ht := (Capped.field hg.edges).tame (l:=l) (f:=f) (v:=fun _ => ∅) (fun _ _ _ => trivial)
  apply (hl.induct (Ready.vac ..) ht (fun r _ _ ha hb _ =>
    ((hg.via r).pathEdge (hp.via r) ha.proj1 ha.proj2).union hb)).change
  intro i
  induction l i with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons,ih];rfl

omit [(i : I) → DecidableEq (D i)] in
theorem slimPath (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Slim.path (g i) (a i) (b i)) :=
  hg.pathList hg.edges
    ((hg.routes hg.edges (hg.base hg.edges)).cell hg.points hg.points ha hb).traces

omit [(i : I) → DecidableEq (D i)] in
theorem moreEdges (hp : Ready m x P) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Slim.newEdges (g i) (P i) (a i) (b i)) :=
  ((hg.prepay hp).slimPath ha hb).diff hp

omit [(i : I) → DecidableEq (D i)] in
theorem spread (hp : Ready m x P) (hs : Ready m x S) :
    Ready m x (fun i => (g i).spread (P i) (S i)) :=
  (hs.mapSet _ fun r _ ha => (hg.via r).block (hp.via r) ha).card

omit [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem known (hf : CanCall m x f) (hp : Ready m x P) (hi : Ready m x i₀) :
    Judge m x (fun i => Known (g i) (f i) (P i) (i₀ i)) := by
  apply Judge.allFixed
  intro j
  have hz := hg.ask.atValue ((reserve m x).readTable (hf.atValue hi) (Ready.fixed _ _ j))
  exact hg.walk hp hz.proj1 hz.proj2

omit [(i : I) → DecidableEq (D i)] in
theorem pin (hs : Ready m x S) (hp : Ready m x P) (ha : Ready m x a) :
    Judge m x (fun i => Pinned (g i) (S i) (P i) (a i)) :=
  hs.anyOf _ fun ⦃_ _ _⦄ r _ hb _ => (hg.via r).walk (hp.via r) (ha.via r) hb

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem entry (hf : CanCall m x f) (hi : Ready m x i₀) :
    Ready m x (fun i => ((g i).ask (f i (i₀ i) center)).1) :=
  (hg.ask.atValue ((reserve m x).readTable (hf.atValue hi) (Ready.fixed _ _ center))).proj1
end Given
end Tempo
