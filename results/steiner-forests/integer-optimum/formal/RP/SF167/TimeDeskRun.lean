import RP.SF167.TimeBandBudget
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

open Flight

theorem Ready.totalCount {A : I → Type} [∀ i,QCode (A i)] [∀ i,Fintype (A i)]
    (h : Ready m x (fun i => (univ:Finset (A i)))) :
    Meter m x (fun i => Fintype.card (A i)) :=
  h.amount.change fun _ => card_univ

namespace Given
variable (hg : Given m x g)
include hg

omit [(i : I) → DecidableEq (D i)] in
theorem bandChart (hn : Ready m x N) (hp : Ready m x p) :
    ∃ d : I → Chart, Small (fun i => m.size (x i)) (fun i => (d i).bits) ∧
      ∀ i,RatesOk (d i) m (p i) ∧
        ∀ a b,(d i).accepts m ((Desk.initial (g i) (N i) (p i)).toll a b) := by
  have hf : Ready m x (fun i v => margin (p i v)) :=
    hg.points.table fun ⦃_ _ _⦄ u _ hv =>
      (Ready.fixed _ _ (200000000:ℚ)).mul ((hg.points.via u).readTable (hp.via u) hv)
  have ht : Ready m x (fun i v => (1-Δ)*p i v) :=
    hg.points.table fun ⦃_ _ _⦄ u _ hv =>
      (Ready.fixed _ _ (1-Δ)).mul ((hg.points.via u).readTable (hp.via u) hv)
  obtain ⟨a,ha,hh⟩ := hf.rates
  obtain ⟨b,hb,hb'⟩ := ht.rates
  obtain ⟨c,hc,hc'⟩ := (hg.initialDesk hn hp).printFields.proj1.chart
  exact ⟨fun i => ((a i).combine (b i)).combine (c i),(ha.add hb).add hc,
    fun i => ⟨⟨fun v => ((hh i v).lift1 _).lift1 _,fun v => ((hb' i v).lift2 _).lift1 _⟩,
      fun x y => (hc' i x y).lift2 _⟩⟩

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem storedDesk {d : I → Chart}
    (hd : Small (fun i => m.size (x i)) (fun i => (d i).bits)) :
    Capped m x (fun i => Flight.Sized (E:=E i) (V:=V i) (d i) m) := by
  have hv := hg.points.totalCount.small
  have he := ((Capped.field hg.edges).pair (Capped.field hg.points)).sets ((hv.mul hv).mul hv)
  have ht := Capped.table hg.points (Capped.table hg.points (Capped.chart hd))
  exact (ht.pair (hg.anyFile.pair he)).ofCode
    (f:=fun i h => (h.toll,h.file,h.quotes)) (fun _ _ => rfl)
    (fun i h e => ⟨e.1,trivial,e.2,fun _ _ => ⟨trivial,trivial⟩⟩)

theorem preset (hn : Ready m x N) (hp : Ready m x p) (k : ℕ) (hs : Ready m x S) :
    Ready m x (fun i => Desk.print (g i) (N i) (p i) k (S i).card (S i)) := by
  have ht := hs.pieces (hp.function hg.points)
  obtain ⟨d,hd,he⟩ := hg.bandChart hn hp
  have hv := hg.points.totalCount.small
  have hr : Small (fun i => m.size (x i)) (fun i => Flight.rent k (Fintype.card (V i))) :=
    (((Small.const _ (1+2*(2*(3*k)+1))).add hv).add (Small.const _ 1)).add hv
  let l := fun i => Flight.pieces (p i) (S i).card (S i)
  let c := fun i => (d i).grow ((l i).length*Flight.rent k (Fintype.card (V i)))
  have hc : Small (fun i => m.size (x i)) (fun i => (c i).bits) :=
    hd.add ((Small.const _ 2).mul (ht.lengthBound.mul hr))
  have hu := (hg.storedDesk hc).tame (l:=l)
    (v:=fun i => Desk.initial (g i) (N i) (p i))
    (f:=fun i => printStep (g i) (N i) (p i) k)
    (fun i t e => (end_size (g i) (N i) k (he i).1 (he i).2 t).relax
       (Nat.mul_le_mul_right _ e.length_le))
  refine (ht.induct (hg.initialDesk hn hp) hu ?_).change fun i => printed ..
  exact fun r _ _ hz hb _ => (hg.via r).push (hn.via r) (hp.via r) hz.proj1 hz.proj2 k hb

theorem reader (hn : Ready m x N) (k : ℕ) (hp : Ready m x p) :
    Ready m x (fun i => Desk.reader (g i) (N i) k (p i)) := by
  have hd := hg.points.universeProd (Ready.fixed m x (univ:Finset (Fin Band.shifts)))
  apply Ready.headOpt
  apply Ready.serial
  apply hd.biUnion
  intro J j y r v hv _
  have ht := hg.via r
  exact (ht.preset (hn.via r) (hp.via r) k (ht.area (hp.via r) hv)).printFields.proj2.proj2

end Given
end Tempo
