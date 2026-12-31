import RP.SF165.Supply.TimePublic

/-! Removing free support, settling one-name claims and re-computing
a canonical physical order are polynomial in both joint models. -/
namespace R65.Supply.Cost
noncomputable section
open Tempo (Scale Word)
open Tempo.Joint
open QCode Finset
open R67 hiding Net Menu Width Pouch center packSize prec Setup
open R65.Supply.Sale
open scoped Classical

variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i,V i} {e : ∀ i,E i} {d : ∀ i,D i}
    {T : I → Type} [∀ i,QCode (T i)] [∀ i,DecidableEq (T i)]
    {f : ∀ i,T i → Menu (D i)}
    {Y U : ∀ i,T i → ℚ} {q : ∀ i,V i → V i → ℚ}
    {M L B : ∀ i,Finset (T i)} {i₀ : ∀ i,T i}
    {r c t : I → ℚ}

open R65.Supply.Pins
variable {h : ∀ i,History (E i)} {s : ∀ i,Mask (D i) → ℚ}
    {K L₀ Z₀ : ∀ i, Finset (Mask (D i))} {u : ∀ i,Mask (D i)}
    {R H : ∀ i, Finset (D i)} {Z : ∀ i, Finset (V i × V i)}
    {b₀ : ∀ i, ListOf (D i)}
    {goods : ∀ i,Finset (Material (E i) (D i))}
    {ticket : ∀ i, Option (Task (V i) (D i))}
    {v : ∀ i,Mask (D i) → Option (D i)}
    {p : ∀ i,Option (D i)}

theorem graph (hg : Given m x g) (hp : Ready m x P) (ha : Ready m x H) :
    Given m x (fun i => Pins.graph (g i) (P i) (H i)) := by
  refine ⟨hg.points,hg.edges.universeSum hg.names,
    hg.names.universeSum (hg.points.universeProd hg.points),?_,?_,?_,fun _ => rfl,fun _ => rfl⟩
  · intro J j y r u hu
    apply hu.bySum
    · exact fun s _ he hj => (hg.ends (r.comp s) _ he).change fun i => by rw [hj];rfl
    intro K k z q d hd he
    have hv := hg.ask (r.comp q) d hd
    exact ((hd.setMem (ha.via (r.comp q))).ite hv (hv.proj1.zip hv.proj1)).change
      fun i => by rw [he];rfl
  · intro J j y r u hu
    apply hu.bySum
    · exact fun s _ he hj => (hg.ask (r.comp s) _ he).change fun i => by rw [hj];rfl
    exact fun _ _ he hj => he.change fun i => by rw [hj];rfl
  intro J j y r u hu
  apply hu.bySum
  · exact fun s _ he hj => ((he.setMem (hp.via (r.comp s))).ite
      (Ready.fixed _ _ 0) (hg.cost (r.comp s) _ he)).change fun i => by rw [hj];rfl
  exact fun _ _ _ hj => (Ready.fixed _ _ (0:ℚ)).change fun i => by rw [hj];rfl

omit [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (D i)] in
theorem ship (hg : Given m x g) (hp : Ready m x P) (hu : Ready m x goods) :
    Ready m x (fun i => Pins.ship (P i) (goods i)) := by
  have hk := hg.edges.keep (fun i e => Sum.inl e ∈ goods i)
    (fun r _ he _ => (he.left _).setMem (hu.via r))
  apply (hk.diff hp).change
  intro i
  ext e
  simp [Pins.ship]

omit [∀ i,DecidableEq (D i)] [∀ i,Fintype (D i)] [∀ i,Fintype (V i)] in
theorem jobs (D : I → Type) [∀ i,QCode (D i)] [∀ i,DecidableEq (D i)] (hz : Ready m x Z) :
    Ready m x (fun i => Pins.jobs (D i) (Z i)) := by
  have ht := hz.image (fun i => (Sum.inr : V i × V i → Task (V i) (D i)))
    (fun _ _ hv _ => hv.right _)
  exact ht.change fun _ => by ext a;cases a <;> simp [Pins.jobs]

omit [∀ i,DecidableEq (D i)] [∀ i,Fintype (D i)] [∀ i,Fintype (V i)]
     [∀ i,DecidableEq (V i)] in
theorem decode (ht : Ready m x ticket) :
    Ready m x (fun i => Pins.decode (ticket i)) := by
  apply ht.byOption
  · exact fun _ h => (Ready.none ..).change fun i => by rw [h];rfl
  intro J j y r z hz he
  apply hz.bySum
  · exact fun _ _ hd h => hd.some.change fun i => by rw [he,h];rfl
  exact fun _ _ _ h => (Ready.none ..).change fun i => by rw [he,h];rfl

omit [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)] in
theorem silent (hg : Given m x g) (hp : Ready m x p) (hu : Ready m x u) :
    Judge m x (fun i => R65.Supply.silent (p i) (u i)) := by
  have ha := hg.names.forAll (fun i d => p i=some d → u i d=0)
    fun r _ hd _ =>
      ((hp.via r).eq hd.some).imp (((hg.names.via r).readTable (hu.via r) hd).eq (Ready.fixed _ _ 0))
  apply ha.iff
  intro i
  cases p i <;> simp [R65.Supply.silent]

omit [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)] in
theorem keep (hg : Given m x g) (hz : Ready m x Z₀) (hs : CanCall m x s) (hv : CanCall m x v) :
    Ready m x (fun i => R65.Supply.keep (Z₀ i) (s i) (v i)) := by
  have hn : Ready m x (fun i => paidRows (Z₀ i) (s i)) :=
    hz.keep _ fun r _ hu _ => (Ready.fixed _ _ 0).ratLt (hs r _ hu)
  apply hn.keep
  intro J j y r z he _
  apply (hn.via r).forAll
  intro K k w q a ha _
  exact (ha.ne (he.via q)).imp (silent (hg.via (r.comp q)) (hv (r.comp q) _ ha) (he.via q))

theorem submit (hh : Public m x g P h) (hs : CanCall m x s) (ht : Ready m x t)
    (hb : ListWord m x b₀) (full : Bool) (ha : Ready m x H)
    (hu : Ready m x goods) (hk : Ready m x K) (hl : Ready m x L₀) :
    Ready m x (fun i => Pins.submit (g i) (P i) (h i) (s i) (t i) (b₀ i) full
      (H i) (goods i) (K i) (L₀ i)) := by
  have hg := graph hh.graph hh.prior ha
  have hf := shelf hh hs ht hb full
  have hw : CanCall m x (fun i => Pins.reward (g i) (P i) (h i) (s i) (t i) (b₀ i) full
      (H i) (goods i) (L₀ i)) := by
    intro J j y r z he
    exact (he.setMem (hl.via r)).ite
      (earned (hg.via r) (hf.via r) ((cappedPrize hh hs ht).via r) (hu.via r) he)
      (publicPrize hh hs ht r _ he)
  have hm : CanCall m x (fun i => Pins.mode (g i) (P i) (h i) (s i) (t i) (b₀ i) full
      (H i) (goods i) (L₀ i)) := by
    intro J j y r z he
    exact (he.setMem (hl.via r)).ite
      (decode (realized (hg.via r) (hf.via r) (hu.via r) he)) (Ready.none ..)
  have hz := keep hh.graph (hk.union hl) hw hm
  have hp := ship hh.graph hh.prior hu
  exact (hp.bid (hh.graph.compressed hh.prior hp) hz).zip (hz.zip (hh.graph.bill hp))

end
end R65.Supply.Cost
