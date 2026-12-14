import ST.Tuples
/-! Every price expression associated to a static item uses ordinary
rational arithmetic and comparisons. All shapes are independent of the
input word. -/
namespace ST.Time
open KSum BT Deal

variable {Γ : Scope}

theorem discount (d : ℕ) (v : Γ.I → Field → ℚ)
    (h : ∀ fld, Fast Γ (fun i => v i fld)) :
    Fast Γ (fun i => Money.discount d (v i)) := by
  have two := Fast.const (Γ:=Γ) (2:ℚ)
  have rate := Fast.const (Γ:=Γ) (1/(d:ℚ))
  have high := Fast.const (Γ:=Γ) (1/((d:ℚ)+1))
  have a := ((h .p).qdiv two).qadd (h .q)
  have gain := (h .l').qsub (h .l)
  have right := (h .r').qsub (h .r)
  have slide := ((((h .p).qsub (h .q)).qdiv two).qadd (h .l')).qsub (h .z)
  have xm := (a.qadd (h .r')).qsub (h .x')
  have n := (a.qadd (h .l')).qsub (h .u')
  have alt := (gain.qadd (h .r')).qsub (h .u')
  have t := h .tax
  exact qmax (Fast.const 0) (qmin ((gain.qsub t).qmul rate)
    (qmin ((slide.qsub t).qmul high) (qmin ((xm.qsub t).qmul rate)
      (qmin (((n.qadd right).qsub t).qmul rate) (((qmax n alt).qsub t).qmul rate)))))

variable {Q : Type} [DecidableEq Q]

omit [DecidableEq Q] in
theorem charges (x : Item Q) {f : Γ.I → Q → ℚ}
    (h : ∀ r, Fast Γ (fun i => f i r)) (k : Q) (fld : Field) :
    Fast Γ (fun i => x.bookQ (f i) k fld) := by
  unfold Item.bookQ
  apply sumFixed
  intro r
  exact (Fast.const _).qmul (h r)

omit [DecidableEq Q] in
theorem rate (x : Item Q) {f : Γ.I → Q → ℚ} (h : ∀ r, Fast Γ (fun i => f i r)) :
    Fast Γ (fun i => x.rating (f i)) := by
  unfold Item.rating
  apply Fast.qsub
  · apply sumFixed;intro r
    exact (Fast.const _).qmul (h r)
  apply sumFixed;intro k
  exact discount _ (fun i => x.bookQ (f i) k) (fun fld => charges x h k fld)

omit [DecidableEq Q] in
theorem paid (x : Item Q) {f : Γ.I → Q → ℚ} (h : ∀ r, Fast Γ (fun i => f i r)) :
    Fast Γ (fun i => x.pay (f i)) := sumFixed _ f h

variable {V E : Γ.I → Type} [∀ i, Enc (V i)] [∀ i, Enc (E i)]
    [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)]
    [∀ i, Fintype (V i)]

structure Known (Γ : Scope) {V E : Γ.I → Type} [∀ i, Enc (V i)] [∀ i, Enc (E i)]
    [∀ i, Fintype (V i)] (g : ∀ i, Problem (V i) (E i)) : Prop where
  graph : GraphData Γ (fun i => (g i).graph) (fun i => (g i).cost)
  es : Fast Γ (fun i => (g i).es)
  ts : Fast Γ (fun i => (g i).ts)
  dom : Fast Γ (fun i => (Finset.univ : Finset (V i)))

variable {g : ∀ i, Problem (V i) (E i)}

namespace Known

omit [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)] in
theorem via (d : Known Γ g) {Δ : Scope} (u : Sub Δ Γ) : Known Δ (fun i => g (u i)) :=
  ⟨d.graph.via u,d.es.via u,d.ts.via u,d.dom.via u⟩

omit [∀ i, DecidableEq (E i)] in
theorem shortest (d : Known Γ g) {e : ∀ i, V i × V i} (h : Fast Γ e) :
    Fast Γ (fun i => Distance.shortest (g i).graph (g i).es (g i).cost (e i).1 (e i).2) :=
  d.graph.shortest d.es h.fst h.snd

omit [∀ i, DecidableEq (E i)] in
theorem path (d : Known Γ g) {e : ∀ i, V i × V i} (h : Fast Γ e) :
    Fast Γ (fun i => (g i).path (e i)) :=
  (d.shortest h).getD ((Fast.const 0).pair Fast.nil)

variable [Fintype Q] [Enc Q] {f : ∀ i, Q → V i}

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem endpoints {v : Γ.I → Q×Q} (w : Fast Γ v) (hf : Fast Γ f) :
    Fast Γ (fun i => Problem.embed (f i) (v i)) :=
  (hf.lookup w.fst).pair (hf.lookup w.snd)

omit [∀ i, DecidableEq (E i)] in
theorem lengths (d : Known Γ g) (x : Item Q) (hf : Fast Γ f) (r : Q) :
    Fast Γ (fun i => (g i).costs x (f i) r) :=
  (d.path (endpoints (Fast.const (x.physical.ends r)) hf)).fst

omit [∀ i, Fintype (V i)] in
theorem links (x : Item Q) (hf : Fast Γ f) :
    Fast Γ (fun i => Problem.links x (f i)) :=
  (Fast.const x.current.used).image _ fun u _ hz _ =>
    endpoints ((Fast.const x.current.net.ends).lookup hz) (hf.via u)

theorem paths (d : Known Γ g) (x : Item Q) (hf : Fast Γ f) :
    Fast Γ (fun i => (g i).paths x (f i)) :=
  (Fast.const (activeRows x.sheet x.current)).biUnion _ fun u _ hz _ =>
    ((d.via u).path (endpoints ((Fast.const x.physical.ends).lookup hz) (hf.via u))).snd.toFinset

theorem project (d : Known Γ g) (x : Item Q) (hf : Fast Γ f) :
    Fast Γ (fun i => (g i).project x (f i)) := by
  have f0 := d.lengths x hf
  exact (links x hf).pair ((d.paths x hf).pair ((rate x f0).pair (paid x f0)))

end Known
end ST.Time
