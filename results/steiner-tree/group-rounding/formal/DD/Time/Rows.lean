import DD.Time.Project
import DD.LLP.Rows
namespace DD.Time
open KSum KSum.BT
noncomputable section
variable {Γ Δ : Scope} {I : Γ.I → Type}
    [∀ i, Enc (I i)] [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)]
    {J : ∀ i, Finset (I i)} {x a c : ∀ i, I i → ℚ}
    {r : ∀ i, (I i → ℚ) × ℚ}
    {R : ∀ i, List ((I i → ℚ) × ℚ)} {ε δ : Γ.I → ℚ} {N : Γ.I → ℕ}
variable {V : Γ.I → Type} [∀ i, Enc (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
  {F : ∀ i, I i → Finset (V i)} {U : ∀ i, List (V i)} {M : ∀ i, List (I i)}
  {B : ∀ i, Finset (V i)} {atom : ∀ i, V i → I i}


omit [∀ i, Fintype (V i)] in
theorem hit (dom : Universe Γ I) (f : Fast Γ F) (u : Fast Γ B) :
    Fast Γ (fun i => LLP.hit (K:=ℚ) (F i) (B i)) := by
  apply dom.tabulate
  intro Θ v y h
  have cell := (f.via v).lookup h
  exact Fast.ite ((u.via v).disjoint cell) (Fast.const (0:ℚ)) (Fast.const (1:ℚ))

omit [∀ i, Fintype (V i)] in
theorem pairRow (dom : Universe Γ I) (f : Fast Γ F) (u : Fast Γ B) :
    Fast Γ (fun i => LLP.both (K:=ℚ) (F i) (B i)) := by
  have x := hit dom f u
  apply dom.tabulate
  intro Θ v y h
  have cell := (f.via v).lookup h
  have flag := Fast.ite ((u.via v).subset cell) (Fast.const (1:ℚ)) (Fast.const (0:ℚ))
  exact ((x.via v).lookup h).qadd flag

omit [∀ i, Fintype (V i)] in
theorem table (dom : Universe Γ I) (f : Fast Γ F) (u : Fast Γ U) (l : Fast Γ M) :
    Fast Γ (fun i => LLP.table (K:=ℚ) (F i) (U i) (M i)) := by
  have a := u.map (fun i x => (LLP.hit (K:=ℚ) (F i) {x},(1:ℚ)))
    (fun e _ h _ => (hit (dom.via e) (f.via e) h.setSingleton).pair (Fast.const 1))
  have b := u.map (fun i x =>
      ((fun y => -LLP.hit (K:=ℚ) (F i) {x} y),(-1:ℚ)))
    (fun e _ h _ =>
      ((dom.via e).tabulate _ (fun t _ k =>
        negate (((hit (dom.via e) (f.via e) h.setSingleton).via t).lookup k))).pair (Fast.const (-1:ℚ)))
  have g := l.map (fun i x => (LLP.both (K:=ℚ) (F i) (F i x),(2:ℚ)))
    (fun e _ h _ => (pairRow (dom.via e) (f.via e) ((f.via e).lookup h)).pair (Fast.const 2))
  exact (a.append b).append g

omit [∀ i, Fintype (V i)] in
theorem mu (h : Fast Γ J) (f : Fast Γ F) (s : Fast Γ x) (u : Fast Γ B) :
    Fast Γ (fun i => Clock.mu (J i) (F i) (x i) (B i)) := by
  apply h.sum
  intro Θ e _ k _
  exact Fast.ite ((u.via e).disjoint ((f.via e).lookup k)) (Fast.const (0:ℚ))
    ((s.via e).lookup k)

theorem repair (dom : Universe Γ I) (h : Fast Γ J) (f : Fast Γ F) (u : Fast Γ B)
    (m : Fast Γ atom) (y : Fast Γ x) (t : Fast Γ ε) :
    Fast Γ (fun i => LLP.repair (J i) (F i) (B i) (atom i) (x i) (ε i)) := by
  have one := Fast.const (Γ:=Γ) (1:ℚ)
  have k := one.qsub ((Fast.const (5:ℚ)).qmul t)
  apply dom.tabulate
  intro Δ b a ha
  refine ((k.via b).qmul ((y.via b).lookup ha)).qadd (Fast.sum (u.via b) _ ?_)
  intro Θ z w hw _
  let q := b.comp z
  have test := (ha.via z).eq ((m.via q).lookup hw)
  have pay := (one.via q).qsub ((k.via q).qmul
    (mu (h.via q) (f.via q) (y.via q) hw.setSingleton))
  exact Fast.ite test pay (Fast.const (0:ℚ))

end
end DD.Time
