import RP.Exchange.Trial

/-! A separating length potential on the actual graph. At time m each
ordinary pendant edge is tight. At time m+1 the stars are tight. -/
namespace Exchange
open Finset
open scoped Classical
noncomputable section
variable {d b n : ℕ} (m : ℕ)
def probe (x : Leaf d b n) (v : Vertex d b n) :=
  if v = terminal x then m+1 else
    match x.2 with
    | .inl j => if v = node (sp x.1 j.castSucc) then 1 else 0
    | .inr _ => 0

theorem at_leaf (x t : Leaf d b n) : probe m x (terminal t) = if t = x then m+1 else 0 := by
  rcases x with ⟨i,j|p⟩ <;> rcases t with ⟨i',z⟩ <;> simp [probe,node,terminal,leafId,sp]

theorem at_center (x : Leaf d b n) (G : Hub d b) : probe m x (center G) = 0 := by
  rcases x with ⟨i,j|p⟩ <;> simp [probe,node,center,terminal]

theorem at_stem (x : Leaf d b n) (i : Arm d b) (p : Stem n) :
    probe m x (node (sp i p)) ≤ 1 := by
  rcases x with ⟨u,j|q⟩ <;> simp [probe,node,terminal,leafId,sp]
  split <;> omega

theorem at_parent (x : Leaf d b n) (i : Arm d b) (p : Stem n) :
    probe m x (parent (sp i p)) ≤ 1 := by
  change probe m x (up i p) ≤ _
  unfold up
  split
  · rcases x with ⟨u,j|q⟩ <;> simp [probe,node,root,terminal]
  exact at_stem ..

theorem at_pair (x t : Leaf d b n) :
    probe m x (terminal t) = probe m x (parent (leafId t)) +
      (if t=x then oldRate m (leafId t).2 else 0) := by
  rw [at_leaf]
  rcases x with ⟨i,j|u⟩ <;> rcases t with ⟨a,p|v⟩ <;>
    simp [probe,terminal,node,parent,leafId,sp,atPos,oldRate,Ne.symm (Fin.castSucc_ne_last _)]
  split <;> omega

def lip (m : ℕ) (x y : Leaf d b n) (u v : Vertex d b n) (a : ℕ) :=
  probe m x u + probe m y v ≤ probe m x v + probe m y u + a

theorem probe_edge (g : Diagram d b n) (hm : 4 ≤ m) (x y : Leaf d b n) (e : Edge d b n) :
    lip m x y (g.graph.ends e).1 (g.graph.ends e).2 (price m e) := by
  rcases e with ⟨i,j|t⟩|w
  · have h₁ := at_stem m x i j
    have h₂ := at_parent m y i j
    have hp : 2 ≤ oldRate m (sp i j).2 := by simp [oldRate,sp];split <;> omega
    change lip m x y (node (sp i j)) (parent (sp i j)) (oldRate m (sp i j).2)
    unfold lip
    omega
  · let z : Leaf d b n := (i,t)
    change lip m x y (terminal z) (parent (leafId z)) (oldRate m (leafId z).2)
    unfold lip
    rw [at_pair m x z,at_pair m y z]
    split_ifs <;> omega
  change lip m x y (terminal w) (center (g.supplier w)) (m+1)
  unfold lip
  rw [at_leaf,at_leaf,at_center,at_center]
  split_ifs <;> omega

theorem route_lip (g : Diagram d b n) (hm : 4 ≤ m) (x y : Leaf d b n) {u v p}
    (h : Trip g.graph (price m) u v p) : lip m x y u v p := by
  induction h generalizing x y with
  | stay => unfold lip;omega
  | edge e => exact probe_edge m g hm x y e
  | reverse _ ih =>
    specialize ih y x
    unfold lip at *
    omega
  | join _ _ ih hh =>
    specialize ih x y
    specialize hh x y
    unfold lip at *
    omega

variable {m s : ℕ} {ε : ℝ} {g : Diagram d b n}
theorem Family.apart (w : Family ε m s g) {x y : Leaf d b n} (h : x ≠ y) :
    2*(m+1) ≤ distance g.graph (price m) (terminal x,terminal y) := by
  have ha := route_lip m g w.weight x y ((g.cap m (by have := w.large;omega)).shortest
    (terminal x,terminal y))
  simp only [lip,at_leaf,ite_true,ite_eq_right h,ite_eq_right (Ne.symm h)] at ha
  omega

structure TrialResult (m s : ℕ) (g : Diagram d b n) : Prop where
  spacing : ∀ x y : Leaf d b n, x ≠ y →
    2*(m+1) ≤ distance g.graph (price m) (terminal x,terminal y)
  value : trial m g ∅ ∅ ∅ = before m d b n + 2*m
  profit : trial m g ∅ ∅ ∅ < trial m g univ ∅ ∅
  star : trial m g univ univ ∅ ≤ d*b*(n+2)*(m+1) + 2*m*(2*d*b)
  stable : ∀ R A K, (g.hubs A).card ≤ s → trial m g ∅ ∅ ∅ ≤ trial m g R A K

theorem Family.trial_result (w : Family ε m s g) : TrialResult m s g where
  spacing _ _ := w.apart
  value := w.trial_old
  profit := w.trial_profit
  star := trial_star m g
  stable R A K h := w.trial_old.trans_le (w.trial_bound R A K h)

/-- All conclusions on one family, with no change of graph when demands are added. -/
theorem exchange_theorem (ε : ℝ) (hε : 0 < ε) :
    ∃ m d n W : ℕ, 0 < W ∧ ∀ s : ℕ, 0 < s →
      ∃ (b : ℕ) (g : Diagram d b n), Physical ε m s W g ∧ Metric m s W g ∧ TrialResult m s g := by
  obtain ⟨m,hm,he⟩ := parameters ε hε
  refine ⟨m,10*m,20*m-2,factor m (10*m),by unfold factor;omega,?_⟩
  intro s hs
  obtain ⟨b,g,hg⟩ := sizes (n:=20*m-2) hm he rfl (by omega) hs
  exact ⟨b,g,hg.physical,hg.metric,hg.trial_result⟩

end
end Exchange
