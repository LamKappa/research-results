import RP.SF165.Stop.FastLeaf

/-! Reading a specified table record by its genuine endpoints and
projecting both item and leaf IDs are polynomial for both scales. -/

namespace R65.Stop.Fast
noncomputable section
open QCode Finset R67 R67.Net Tempo.Joint
open scoped Classical
variable {I J : Type} {m : I → Tempo.Scale} {x : I → Tempo.Word} {y : J → Tempo.Word} {j : J → I}
  {V E D : I → Type}
  [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
  [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
  [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)]
  {g : ∀ i,Net (V i) (E i) (D i)} {P N F : ∀ i,Finset (E i)}
  {S U L : ∀ i,Finset (V i)} {p q : ∀ i,V i → ℚ}
  {a b c : I → ℚ} {u v : ∀ i,V i}

open R67.Net.Band

theorem read (hv : Ready m x (fun i => (univ:Finset (V i))))
    (he : Ready m x (fun i => (univ:Finset (E i))))
    {d : ∀ i,Desk.Printed (V i ⊕ V i) (E i ⊕ V i)}
    (hd : Ready m x d) (hu : Ready m x u) (ha : Ready m x a) :
    Ready m x (fun i => Leaf.read (d i) (u i) (a i)) := by
  have h := hd.printFields
  have hw := h.proj2.proj2
  have hh := hv.universeSum hv
  have hr := hu.left V
  have ht := h.proj1.cell hh hh hr hr
  have hf := (h.proj2.proj1.cell hh hh hr hr).terms
  have hg := (Ready.fixed m x true).zip ((left_part he hf.proj1).zip (right_part hv hf.proj2))
  have hj : Ready m x (fun i => (d i).quotes.image fun e =>
      (false,e.1.toLeft,e.2.toRight)) :=
    hw.image _ fun r _ h' _ => (Ready.fixed _ _ false).zip
      ((left_part (he.via r) h'.proj1).zip (right_part (hv.via r) h'.proj2))
  exact (hw.eq (Ready.vac ..)).ite
    ((ht.ratLt ha.negate).ite hg.singleton (Ready.vac ..)) hj

theorem search (hg : Given m x g) (hn : Ready m x N) (hs : Ready m x S)
    (hp : Ready m x p) (hq : Ready m x q) (hu : Ready m x u)
    (hc : Ready m x c) (k : ℕ) :
    Ready m x (fun i => Leaf.test (g i) (N i) (S i) (p i) (q i) (u i) (c i) k) := by
  have h := pendant hg hp hq
  have he := h.points.universeProd (Ready.fixed m x (univ:Finset (Fin shifts)))
  have hr := reward hg.points hp hs
  have ht := combine hn hg.points
  apply he.biUnion
  intro J j y r v hv _
  have hw := h.via r
  have hd := hw.preset (ht.via r) (hr.via r) k (hw.area (hr.via r) hv)
  exact read (hg.points.via r) (hg.edges.via r) hd (hu.via r) (hc.via r)

end
end R65.Stop.Fast
