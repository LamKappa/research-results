import BOne.LineEstimate

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 800000
open scoped Classical Topology
namespace BOne.Line
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter

/-! Remove the auxiliary projection coordinates by compactness of
the cube. Neither the centers nor their ambient spaces need converge. -/
open Circle Set
abbrev Data := ℝ × ℝ × ℝ

def cube : Set Data := Icc (-1,-1,-1) (1,1,1)
def sum (u v : Data) := u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
def proofCost (r s t : ℝ) (z : Data × Data) :=
  envelope z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2.1 z.2.2.2 r s t

variable {a b c r s t F : ℝ}

theorem local_exclusion (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (bad : F < trial a b c r s t) :
    ∀ᶠ u in 𝓝 ((a,b,c):Data), ∀ v ∈ cube,
      0 < sum (a,b,c) v ∨ sum u v < 0 ∨ F < proofCost r s t (u,v) := by
  apply (show IsCompact cube from isCompact_Icc).eventually_forall_of_forall_eventually
  intro v _
  rcases lt_trichotomy (sum (a,b,c) v) 0 with hn|he|hp
  · have h : ContinuousAt (fun z : Data × Data => sum z.1 z.2) ((a,b,c),v) := by
      unfold sum;fun_prop
    filter_upwards [h.eventually (gt_mem_nhds hn)] with z hz using .inr (.inl hz)
  · have h : ContinuousAt (proofCost r s t) ((a,b,c),v) := by
      unfold proofCost envelope slope Circle.chord
      fun_prop (disch:=positivity)
    have h' : F < proofCost r s t ((a,b,c),v) := by
      apply bad.trans_eq
      exact (envelope_eq ha hb hc he r s t).symm
    filter_upwards [h.eventually (lt_mem_nhds h')] with z hz using .inr (.inr hz)
  have h : ContinuousAt (fun z : Data × Data => sum (a,b,c) z.2) ((a,b,c),v) := by
    unfold sum;fun_prop
  filter_upwards [h.eventually (lt_mem_nhds hp)] with z hz using .inl hz

variable {X K : Type} [Field K] [MetricSpace X] [CompleteSpace X]
  {M : Model K X} {f : Fan M.T}

omit [CompleteSpace X] in
theorem implies_robust (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (bad : f.charge M.A r s t < trial a b c r s t)
    (h : ∀ i j k : ℝ, 0 < i → 0 < j → 0 < k → ¬f.holds i j k →
      ∃ v ∈ cube, sum (a,b,c) v ≤ 0 ∧ 0 < sum (i,j,k) v ∧
      proofCost r s t ((i,j,k),v) ≤ f.charge M.A r s t) :
      f.robust a b c := by
  have pos : ∀ᶠ z : Data in 𝓝 (a,b,c), 0 < z.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2 :=
    ((continuous_fst.tendsto _).eventually (lt_mem_nhds ha)).and
     ((((continuous_fst.comp continuous_snd).tendsto _).eventually (lt_mem_nhds hb)).and
      (((continuous_snd.comp continuous_snd).tendsto _).eventually (lt_mem_nhds hc)))
  unfold Fan.robust
  filter_upwards [pos,local_exclusion ha hb hc bad] with z hp he
  by_contra hn
  obtain ⟨v,hv,h0,h1,h2⟩ := h _ _ _ hp.1 hp.2.1 hp.2.2 hn
  rcases he v hv with h|h|h
  · exact h0.not_gt h
  · exact h1.not_ge h.le
  exact h2.not_gt h

end BOne.Line
