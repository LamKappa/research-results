import DD.Time.Point
namespace DD.Time
open KSum KSum.BT
noncomputable section
variable {Γ Δ : Scope} {I : Γ.I → Type}
    [∀ i, Enc (I i)] [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)]
    {J : ∀ i, Finset (I i)} {x a c : ∀ i, I i → ℚ}
    {r : ∀ i, (I i → ℚ) × ℚ}
    {R : ∀ i, List ((I i → ℚ) × ℚ)} {ε δ : Γ.I → ℚ} {N : Γ.I → ℕ}


theorem negate {x : Γ.I → ℚ} (h : Fast Γ x) :
    Fast Γ (fun i => -(x i)) :=
  ((Fast.const (0:ℚ)).qsub h).congr (fun _ => zero_sub _)

theorem dot (h : Fast Γ J) (f : Fast Γ a) (g : Fast Γ x) :
    Fast Γ (fun i => LLP.dot (J i) (a i) (x i)) :=
  h.sum (fun i j => a i j * x i j) (fun u _ v _ =>
    ((f.via u).lookup v).qmul ((g.via u).lookup v))

theorem push (u : Universe Γ I) (s : Fast Γ δ) (v : Fast Γ a) (h : Fast Γ x) :
    Fast Γ (fun i => LLP.push (δ i) (a i) (x i)) := by
  apply u.tabulate
  intro Δ b j t
  have e := ((h.via b).lookup t).qadd ((s.via b).qmul ((v.via b).lookup t))
  exact (Fast.ite ((Fast.const (0:ℚ)).qle e) e (Fast.const (0:ℚ))).congr fun i =>
    (max_def _ _).symm

theorem scan (h : Fast Γ J) (s : Fast Γ R) (e : Fast Γ ε) (v : Fast Γ x) :
    Fast Γ (fun i => (R i).find? (LLP.test (J i) (ε i) (x i))) := by
  apply s.find?
  intro Δ u _ t _
  exact ((dot (h.via u) t.fst (v.via u)).qadd (e.via u)).qlt t.snd

theorem improve (dom : Universe Γ I) (h : Fast Γ J) (s : Fast Γ R) (val : Fast Γ c)
    (e : Fast Γ ε) (d : Fast Γ δ) (v : Fast Γ x) :
    Fast Γ (fun i => update (J i) (R i) (c i) (ε i) (δ i) (x i)) := by
  apply (scan h s e v).optionCases
  · intro Δ u no
    have t : Fast Δ (fun i j => -c (u i) j) :=
      (dom.via u).tabulate _ (fun b _ hj => negate ((val.via (u.comp b)).lookup hj))
    exact (push (dom.via u) (d.via u) t (v.via u)).congr
      fun i => by rw [update,no i]
  · intro Δ u y hy someRow
    exact (push (dom.via u) (d.via u) hy.fst (v.via u)).congr
      fun i => by rw [update,someRow i]

theorem emit_only (h : Fast Γ J) (s : Fast Γ R) (e : Fast Γ ε) (v : Fast Γ x) :
    Fast Γ (fun i => keepRow (J i) (R i) (ε i) (x i)) := by
  apply (scan h s e v).optionCases
  · intro Δ u no
    exact (v.via u).some.congr fun i => by rw [keepRow,no i]
  · intro Δ u _ _ yes
    exact Fast.none.congr fun i => by rw [keepRow,yes i]

omit [∀ i, DecidableEq (I i)] in
theorem zeroRow (dom : Universe Γ I) : Fast Γ (fun i (_ : I i) => (0:ℚ)) :=
  dom.tabulate _ (fun _ _ _ => Fast.const (0:ℚ))

theorem trial_bound (dom : Universe Γ I) (h : Fast Γ J) (s : Fast Γ R) (val : Fast Γ c)
    (e : Fast Γ ε) (d : Fast Γ δ) (n : Fast Γ N) (sn : Small Γ N) :
    Fast Γ (fun i => LLP.trials (J i) (R i) (c i) (ε i) (δ i) (N i) (fun _ => 0)) := by
  let f := fun i => update (J i) (R i) (c i) (ε i) (δ i)
  let g := fun i => keepRow (J i) (R i) (ε i)
  have amount : Small Γ (fun i => rate (c i) (R i) (δ i)) :=
    ((d.space.add val.space).add s.space).plus 4
  have w := vectorBounds dom sn (Poly.const 4) amount
    (fun i => advance (f i) (fun _ => 0)) (fun i => point (J i) (R i) (c i) (ε i) (δ i))
  refine (efficient (step:=f) (emit:=g) n sn (zeroRow dom) w ?_ ?_).congr
    (fun i => (same_trials ..).symm)
  · exact fun u _ v => improve (dom.via u) (h.via u) (s.via u) (val.via u)
      (e.via u) (d.via u) v
  · exact fun u _ v => emit_only (h.via u) (s.via u) (e.via u) v

end
end DD.Time
