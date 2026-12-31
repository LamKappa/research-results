import DD.Time.Access
import DD.Scale.Quotient
namespace DD.Time
open KSum KSum.BT
noncomputable section
variable {Γ Δ : Scope} {V E : Γ.I → Type}
    [∀ i, Enc (V i)] [∀ i, Enc (E i)] [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)]
    [∀ i, Fintype (V i)] [∀ i, Fintype (E i)]
    {G : ∀ i, Network (V i) (E i)} {w : ∀ i, E i → ℚ}
    {vs T : ∀ i, List (V i)} {es : ∀ i, List (E i)}
    {P : ∀ i, Finset (E i)} {r : ∀ i, V i}
    {f g : ∀ i, V i → V i} {b : Γ.I → ℚ} {N : Γ.I → ℕ}


open DD.Scale
namespace Access
variable (h : Access Γ G w vs es)
include h
omit [∀ i, DecidableEq (E i)] in
theorem extend_net (hf : Fast Γ f) (hr : Fast Γ r) (hb : Fast Γ b) :
    GraphData Γ (fun i => augment (G i) (f i) (r i))
      (fun i => Scale.charge (w i) (b i)) := by
  constructor
  · intro Θ u a p
    apply p.fst.optionCases
    · intro Ψ e n
      have q := p.snd.via e
      have v := q.fst.cond (hr.via (u.comp e)) ((hf.via (u.comp e)).lookup q.snd)
      apply (q.snd.pair v).congr
      intro i
      simp only [augment,n i];rfl
    · intro Ψ e x v m
      exact (h.data.ends (u.comp e) x v).congr fun i => by simp only [augment,m i];rfl
  · intro Θ u a p
    apply p.fst.optionCases
    · intro Ψ e n
      exact ((p.snd.fst.via e).cond (hb.via (u.comp e)) (Fast.const 0)).congr
        fun i => by simp only [Scale.charge,n i];rfl
    · intro Ψ e x v m
      exact (h.data.price (u.comp e) x v).congr fun i => by simp only [Scale.charge,m i];rfl

omit [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)] in
theorem catalog :
    Fast Γ (fun i => Scale.catalog (vs i) (es i)) :=
  (Fast.none.cons (h.ids.map (fun _ => Option.some) (fun _ _ h _ => h.some))).product
    ((Fast.const [false,true]).product h.names)

theorem extend (hf : Fast Γ f) (hr : Fast Γ r) (hb : Fast Γ b) :
    Access Γ (fun i => augment (G i) (f i) (r i)) (fun i => Scale.charge (w i) (b i))
      vs (fun i => Scale.catalog (vs i) (es i)) := by
  have g : Universe Γ (fun _ => Bool) := (Fast.const [false,true]).domain
    fun i x => by cases x <;> simp
  exact ⟨h.extend_net hf hr hb,h.names,h.catalog,h.vertex,h.edge.domOpt.domProd (g.domProd h.vertex)⟩

omit [∀ i, DecidableEq (V i)] in
theorem lines (x : Fast Γ r) (p : Fast Γ P) :
    Fast Γ (fun i => Scale.lines (vs i) (es i) (r i) (P i)) := by
  have a := h.ids.filter (fun i j => decide (j ∈ P i)) (fun u _ v _ => (p.via u).setMem v)
  have c := a.map (fun i => original (r i))
    (fun u _ v _ => v.some.pair ((Fast.const false).pair (x.via u)))
  exact c.append (h.names.map (fun i x => pin (E:=E i) x) fun _ _ v _ =>
    Fast.none.pair ((Fast.const false).pair v))

theorem color (a : Fast Γ f) (x : Fast Γ r) (p : Fast Γ P) {z : ∀ i, V i}
    (t : Fast Γ z) :
    Fast Γ (fun i => colors (G i) (f i) (r i) (vs i) (es i) (P i) (z i)) :=
  ((h.extend_net a x (Fast.const 0)).mergers (h.lines x p)).label t
end Access

omit [∀ i, Fintype (V i)] [∀ i, Fintype (E i)] [∀ i, DecidableEq (V i)] in
theorem projection {Y : ∀ i, Finset (Edge (V i) (E i))} (x : Fast Γ Y) :
    Fast Γ (fun i => Scale.projection (Y i)) := by
  apply x.biUnion (fun _ => unpack)
  intro Δ u t p _
  apply p.fst.optionCases
  · intro Θ v h
    exact Fast.emptySet.congr fun i => by simp [unpack,h i]
  · intro Θ v e k h
    exact k.setSingleton.congr fun i => by simp [unpack,h i]

end
end DD.Time
