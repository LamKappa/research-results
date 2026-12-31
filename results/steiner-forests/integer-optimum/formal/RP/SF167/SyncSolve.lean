import RP.SF167.FrontTime
namespace Tempo
open QCode Finset R67
section
variable {α : Type} [DecidableEq α]

theorem cornerFold (f : (α → ℚ) → ℚ) (l : List α) (z : α → ℚ) :
    l.reverse.foldr (fun i a => R67.pin f a i) z=corners f l z := by
  induction l generalizing z with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons,List.foldr_append,List.foldr_cons,List.foldr_nil,ih,corners]

theorem coordinate (f : (α → ℚ) → ℚ) (l : List α) (z : α → ℚ) (i : α) :
    (l.foldr (fun i a => R67.pin f a i) z i)=z i ∨
    (l.foldr (fun i a => R67.pin f a i) z i)=0 ∨
    (l.foldr (fun i a => R67.pin f a i) z i)=1 := by
  induction l with
  | nil => exact .inl rfl
  | cons j l ih =>
    rw [List.foldr_cons,pin]
    by_cases he : i=j
    · subst j;split <;> simp
    split <;> rw [Function.update_of_ne he] <;> exact ih
end

end Tempo
namespace Tempo
open QCode Finset R67 R67.Net R67.Orders
section
variable {V E D : Type} [DecidableEq E] [QCode V] [QCode D] [QCode E]
    [Fintype E] [Fintype D] [Fintype V] [DecidableEq V] [DecidableEq D]

omit [DecidableEq E] [QCode V] [QCode D] [QCode E] [Fintype E] [Fintype D] [Fintype V] [DecidableEq V] [DecidableEq D] in
theorem cheapest_eq (g : Net V E D) (l : List (Finset E)) (F : Finset E) :
    l.foldr (best g.bill) F=g.cheapestOf F l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons,ih,Net.cheapestOf];rfl

noncomputable def pickup (g : Net V E D) (P : Finset E) (t : Slot) :=
  (Orders.menu g P (g.ordinary (order E) P) (row g (order E) P)).purchase t
noncomputable def roundRun (g : Net V E D) (n : ℕ) (P : Finset E) :=
  (schedule g (order E)).run g n P
theorem round_step (g : Net V E D) (n : ℕ) (P : Finset E) :
    roundRun g (n+1) P =
      g.cheapestOf (row g (order E) P).stop (List.ofFn fun t : Slot =>
        pickup g P t ∪ roundRun g n (P ∪ pickup g P t)) := by
  rw [roundRun,R67.Program.run];rfl
end
end Tempo

/-! Corners -/
namespace Tempo.Joint
open QCode Finset R67
variable {I : Type} {A : I → Type} [∀ i,QCode (A i)] [∀ i,DecidableEq (A i)]
    [∀ i,Fintype (A i)] {m : I → Scale} {x : I → Word} {a : ∀ i,A i}
    {z : ∀ i,A i → ℚ} {f : ∀ i,(A i → ℚ) → ℚ}

theorem Ready.pin (h : Ready m x (fun i => (univ:Finset (A i))))
    (hf : CanCall m x f) (hz : Ready m x z) (ha : Ready m x a) :
    Ready m x (fun i => R67.pin (f i) (z i) (a i)) := by
  have h₀ := h.writeFunc hz ha (Ready.fixed _ _ 0)
  have h₁ := h.writeFunc hz ha (Ready.fixed _ _ 1)
  exact ((hf.atValue h₀).ratLe (hf.atValue h₁)).ite h₀ h₁

theorem Ready.round (h : Ready m x (fun i => (univ:Finset (A i))))
    (hf : CanCall m x f) (hz : Ready m x z) :
    Ready m x (fun i => Jobs.rounded (f i) (z i)) := by
  have ht := (Ready.fixed m x (0:ℚ)).insert
    ((Ready.fixed m x (1:ℚ)).insert (h.mapSet z (fun r a ha =>
      (h.via r).readTable (hz.via r) ha)))
  have hc := Capped.table h (Capped.items ht)
  have hb := hc.tame (l:=fun i => (univ:Finset (A i)).serial.reverse)
    (f:=fun i a w => R67.pin (f i) w a) (v:=z)
    (by
      intro i t _ a
      rcases coordinate (f i) t (z i) a with he|he|he
      · rw [he];exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_univ a)))
      · rw [he];exact mem_insert_self ..
      rw [he];exact mem_insert_of_mem (mem_insert_self ..))
  refine (h.serial.reverse.induct hz hb ?_).change ?_
  · exact fun r _ _ ha hw _ => (h.via r).pin (hf.via r) hw ha
  intro i
  rw [cornerFold,Jobs.same];rfl

theorem Ready.power {c : I → ℚ} (hc : Ready m x c) (n : ℕ) :
    Ready m x (fun i => c i^n) := by
  induction n with
  | zero => exact (Ready.fixed _ _ (1:ℚ)).change fun _ => (pow_zero _).symm
  | succ n ih => exact (ih.mul hc).change fun _ => (pow_succ ..).symm
end Tempo.Joint

/-! Clashes -/
namespace Tempo.Joint
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R67.Pack R67.Orders R67.Net
variable {M : ∀ i,Market (E i) (D i)}
    {σ η : ∀ i,Mask (D i)} {b₀ : ∀ i,Bid (E i) (D i)}
    {u v : ∀ i,Fin (M i).count} {t : I → Slot}
    {z : ∀ i,Pack.Table (Fin (M i).count)} {c : I → ℚ}
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] in
theorem Given.pairing (hg : Given m x g) (hs : Ready m x σ) (hu : Ready m x η) :
    Ready m x (fun i => R67.pair (σ i) (η i)) := by
  have he := hg.names.serial.map (fun i d => σ i d * η i d)
    (fun r _ hd _ =>
      ((hg.names.via r).readTable (hs.via r) hd).timesBit
        ((hg.names.via r).readTable (hu.via r) hd))
  exact he.sumBits.change fun _ => serial_sum ..
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] in
theorem Given.sees (hg : Given m x g) (hs : Ready m x σ) (hb : Ready m x b₀) :
    Judge m x (fun i => (b₀ i).seen (σ i)) :=
  hb.bidFields.proj2.proj1.anyOf _ (fun ⦃_ _ _⦄ r _ hv _ =>
    ((hg.via r).pairing (hs.via r) hv).ne (Ready.fixed _ _ 0))
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.coordinates (hm : Ready m x M) :
    Ready m x (fun i => (univ:Finset (Slot × Fin (M i).count))) :=
  (Ready.fixed m x (univ:Finset Slot)).universeProd hm.papers.ids
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.slotList (hm : Ready m x M) (hs : Ready m x σ) :
    Ready m x (fun i => slotsOf (M i).bid (σ i)) :=
  hm.coordinates.keep _ fun r _ ht _ =>
    (hs.via r).setMem (hm.bidAt r _ ht.proj2).bidFields.proj2.proj2
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.share (hm : Ready m x M) (hs : Ready m x σ) :
    Ready m x (fun i => Bid.fraction (M i).bid (M i).mass (σ i)) := by
  apply hm.papers.ids.setSum
  intro J j y r a ha _
  have ht := (hm.bidAt r a ha).bidFields
  exact ((hs.via r).setMem ht.proj2.proj2).ite (hm.massAt r a ha) (Ready.fixed ..)
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.risk (hm : Ready m x M) (hs : Ready m x σ) (hz : Ready m x z) :
    Ready m x (fun i => Pack.risk (M i).bid (M i).mass (σ i) (z i)) := by
  have ht := hm.slotList hs
  have he := hz.function hm.coordinates
  have hs' := ht.setSum z (fun r a ha _ => he r a ha)
  have hw := ht.setSum (fun i a => z i a * (1-z i a)) (fun r a ha _ =>
    let h := he r a ha
    h.mul ((Ready.fixed _ _ 1).subRat h))
  exact (((hm.share hs).subRat ((Ready.fixed _ _ R67.unit).mul hs')).power 2).add
    ((Ready.fixed _ _ (R67.unit^2)).mul hw)

theorem Public.collision (hh : Public m x g P h) (hm : Ready m x M)
    (hu : Ready m x u) (hv : Ready m x v) :
    Ready m x (fun i => Bid.collision (M i).bid (fun u => refundCap*(g i).publicTime (P i) (h i) u) (u i) (v i)) := by
  have ht := hm.bidAt.atValue hv
  apply (hv.eq hu).ite (Ready.fixed m x (0:ℚ))
  apply (hm.bidAt.atValue hu).bidFields.proj2.proj2.setSum
  intro J j y r z hz _
  exact ((hh.graph.via r).sees hz (ht.via r)).ite ((Ready.fixed _ _ refundCap).mul ((hh.via r).exposure hz)) (Ready.fixed ..)
end Tempo.Joint

/-! Rounding -/
namespace Tempo.Joint
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R67.Pack R67.Orders R67.Net
variable {M : ∀ i,Market (E i) (D i)}
    {σ η : ∀ i,Mask (D i)} {b₀ : ∀ i,Bid (E i) (D i)}
    {u v : ∀ i,Fin (M i).count} {t : I → Slot}
    {z : ∀ i,Pack.Table (Fin (M i).count)} {c : I → ℚ}
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.initialFill (hm : Ready m x M) :
    Ready m x (fun i => Pack.init (M i).mass) :=
  hm.coordinates.table fun ⦃_ _ _⦄ r _ ha =>
    (hm.massAt r _ ha.proj2).div (Ready.fixed _ _ B₀)
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem Given.goods (hg : Given m x g) (hm : Ready m x M) (hz : Ready m x z) :
    Ready m x (fun i => Pack.goods ((M i).prices (g i)) (z i)) := by
  have he := hz.function hm.coordinates
  apply (Ready.fixed m x (univ:Finset Slot)).setSum
  intro J j y r a ha _
  apply (hm.papers.ids.via r).setSum
  intro K k w t b hb _
  let u := r.comp t
  exact ((hg.via u).bill (hm.bidAt u _ hb).bidFields.proj1).mul
    (he u _ ((ha.via t).zip hb))

theorem Public.interference (hh : Public m x g P h) (hm : Ready m x M)
    (hz : Ready m x z) :
    Ready m x (fun i => Pack.interference
      (Bid.collision (M i).bid (fun u => refundCap*(g i).publicTime (P i) (h i) u)) (z i)) := by
  have he := hz.function hm.coordinates
  apply (Ready.fixed m x (univ:Finset Slot)).setSum
  intro J j y r a ha _
  apply (hm.papers.ids.via r).setSum
  intro K k w u b hb _
  apply (hm.papers.ids.via (r.comp u)).setSum
  intro L l x' v c hc _
  let k' := (r.comp u).comp v
  have ht := (hh.via k').collision (hm.via k') (hb.via v) hc
  have hq := he (r.comp u) _ ((ha.via u).zip hb)
  exact (ht.mul (hq.via v)).mul (he k' _ ((ha.via (u.comp v)).zip hc))
omit [(i : I) → DecidableEq (D i)] in
theorem Public.weightedRisk (hh : Public m x g P h) (hm : Ready m x M) (hz : Ready m x z) :
    Ready m x (fun i => ∑ σ ∈ (g i).labels (P i) (h i),
      refundCap*(g i).publicTime (P i) (h i) σ * Pack.risk (M i).bid (M i).mass σ (z i)) :=
  hh.labels.setSum _ fun r _ hs _ =>
    ((Ready.fixed _ _ refundCap).mul ((hh.via r).exposure hs)).mul ((hm.via r).risk hs (hz.via r))

theorem Public.objective (hh : Public m x g P h) (hm : Ready m x M) :
    CanCall m x (fun i => Orders.objective (M i).bid (M i).mass ((M i).prices (g i))
      ((g i).publicTime (P i) (h i)) ((g i).labels (P i) (h i))) := by
  intro J j y r z hz
  have hs := hh.via r
  have hb := hm.via r
  have h₁ := (Ready.fixed (m ∘ j) y (R67.p*R67.unit)).mul (hs.graph.goods hb hz)
  have h₂ := (Ready.fixed (m ∘ j) y (R67.J*R67.unit)).mul (hs.interference hb hz)
  exact (h₁.add h₂).add ((Ready.fixed (m ∘ j) y (R67.J/(2*R67.eta))).mul (hs.weightedRisk hb hz))

theorem Public.rounded (hh : Public m x g P h) (hm : Ready m x M) :
    Ready m x (fun i => Orders.rounded (g i) (P i) (h i) (M i)) :=
  hm.coordinates.round (hh.objective hm) hm.initialFill
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.chosen (hm : Ready m x M) (hz : Ready m x z) (ht : Ready m x t) :
    Ready m x (fun i => Pack.chosen (z i) (t i)) :=
  hm.papers.ids.keep _ fun r _ ha _ =>
    ((hz.function hm.coordinates) r _ ((ht.via r).zip ha)).eq (Ready.fixed ..)

theorem Public.purchase (hh : Public m x g P h) (hm : Ready m x M)
    (ht : Ready m x t) :
    Ready m x (fun i => (Orders.menu (g i) (P i) (h i) (M i)).purchase (t i)) :=
  (hm.chosen (hh.rounded hm) ht).biUnion _ fun r _ ha _ =>
    (hm.bidAt r _ ha).bidFields.proj1
end Tempo.Joint

/-! FinishRun -/
namespace Tempo.Joint
open QCode Finset R67 R67.Net R67.Orders
end Tempo.Joint
namespace Tempo.Joint
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R67.Pack R67.Orders R67.Net
variable {M : ∀ i,Market (E i) (D i)}
    {σ η : ∀ i,Mask (D i)} {b₀ : ∀ i,Bid (E i) (D i)}
    {u v : ∀ i,Fin (M i).count} {t : I → Slot}
    {z : ∀ i,Pack.Table (Fin (M i).count)} {c : I → ℚ}
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem Given.cheapest (hg : Given m x g)
    {l : ∀ i,List (Finset (E i))} (hl : Ready m x l) (hf : Ready m x F) :
    Ready m x (fun i => (g i).cheapestOf (F i) (l i)) := by
  have hb := (Capped.field hg.edges).tame (l:=l) (v:=F)
    (f:=fun i => best (g i).bill) (fun _ _ _ => trivial)
  refine (hl.induct hf hb ?_).change fun i => cheapest_eq ..
  intro J j y r a b ha hb _
  exact (((hg.via r).bill ha).ratLt ((hg.via r).bill hb)).ite ha hb
omit [(i : I) → DecidableEq (D i)] in
theorem Given.ordinary (hg : Given m x g) (hp : Ready m x P) :
    Ready m x (fun i => (g i).ordinaryOut (order (E i)) (P i)) :=
  ((hg.ordinaryData hp).replay (Ready.vac m x E)).change
    fun _ => by rw [empty_union];rfl

theorem Given.pickup (hg : Given m x g) (hp : Ready m x P) (ht : Ready m x t) :
    Ready m x (fun i => Tempo.pickup (g i) (P i) (t i)) :=
  (hg.ordinaryData hp).purchase (hg.row hp) ht

theorem Given.levelRun (hg : Given m x g) (hp : Ready m x P) (n : ℕ) :
    Ready m x (fun i => roundRun (g i) n (P i)) := by
  induction n generalizing I with
  | zero => exact hg.ordinary hp
  | succ n ih =>
    let f := fun (i : I) (t : Slot) => Tempo.pickup (g i) (P i) t ∪
      roundRun (g i) n (P i ∪ Tempo.pickup (g i) (P i) t)
    have ht : Ready m x (fun i => List.ofFn (f i)) := by
      apply (Meter.fixed m x slots).ofFn
      intro J j y r t ht
      have h₁ := hg.via r
      have he := h₁.pickup (hp.via r) ht
      exact he.union (ih h₁ ((hp.via r).union he))
    exact (hg.cheapest ht (hg.row hp).register.proj1).change fun i => (round_step ..).symm
omit [(i : I) → DecidableEq (D i)] in
theorem Given.finish (hg : Given m x g) (hf : Ready m x F) :
    Ready m x (fun i => (g i).finish (order (E i)) (F i)) :=
  hg.possible.ite (hg.prune hg.edges.serial (hg.free.union hf)).some (Ready.none ..)

theorem Given.deep (hg : Given m x g) :
    Ready m x (fun i => Orders.output (g i)) :=
  hg.finish (hg.levelRun hg.free R67.depth)

theorem Given.solve (hg : Given m x g) :
    Ready m x (fun i => Solver.solve (g i)) :=
  hg.possible.ite ((hg.guard hg.edges.serial).ite (hg.pre hg.edges.serial).some hg.deep)
    (Ready.none ..)
end Tempo.Joint
