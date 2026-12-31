import RP.SF165.Stop.Assignment
import RP.SF167.SyncProposal

/-! The deterministic minimum-overlap assignment uses only fixed-index
arrays, subset tests and additions of actual input-scale rewards. -/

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

open R65.Stop.Units
variable {W : I → Type} [∀ i,QCode (W i)]
    {l : ∀ i,List (W i)} {w : ∀ i,W i}
    {r : ∀ i, Row (W i)} {area : ∀ i,W i → Finset (V i)}
    {z : I → Cell}

omit [∀ i,Fintype (V i)] in
theorem cover (ha : CanCall m x area) (hl : Ready m x l) :
    Ready m x (fun i => covered (area i) (l i)) :=
  (hl.map area (fun r _ hw _ => ha r _ hw)).toSet.biUnion (fun _ => id)
    (fun _ _ hs _ => hs)

theorem cells (m : I → Tempo.Scale) (x : I → Tempo.Word) :
    Ready m x (fun _ => (univ : Finset Cell)) := Ready.fixed m x _

theorem place (hr : Ready m x r) (hw : Ready m x w) (hz : Ready m x z) :
    Ready m x (fun i => Units.place (r i) (z i) (w i)) := by
  apply (cells m x).table
  intro J j y a t ht
  have he := (cells _ _).readTable (hr.via a) ht
  exact (ht.eq (hz.via a)).ite ((hw.via a).cons he) he

omit [∀ i,Fintype (V i)] in
theorem issue (ha : CanCall m x area) (hp : CanCall m x p)
    (hr : Ready m x r) (hw : Ready m x w) :
    Ready m x (fun i => Units.issue (area i) (p i) (w i) (r i)) := by
  apply place hr hw
  apply Ready.cheapest (cells m x).serial _ (Ready.fixed _ _ Units.first)
  intro J j y b t ht
  have hh := cover (ha.via b) ((cells _ _).readTable (hr.via b) ht)
  exact ((ha b _ (hw.via b)).inter hh).setSum _
    (fun u _ hv _ => hp (b.comp u) _ hv)

theorem size {V W : Type} [DecidableEq V] (a : W → Finset V) (p : V → ℚ)
    (l : List W) (j : Cell) : (assign a p l j).length ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons w l ih =>
    rw [assign,List.foldr_cons,Units.issue,Units.place,List.length_cons]
    split
    · exact Nat.succ_le_succ ih
    exact Nat.le_succ_of_le ih

omit [∀ i,Fintype (V i)] in
theorem assignment (ha : CanCall m x area) (hp : CanCall m x p) (hl : Ready m x l) :
    Ready m x (fun i => assign (area i) (p i) (l i)) := by
  have hz : Ready m x (fun i (_ : Cell) => ([]:List (W i))) :=
    (cells m x).constantTable (Ready.nil ..)
  have ht := (Capped.table (cells m x) ((Capped.tape hl).list hl.lengthBound)).tame
    (l:=l) (v:=fun i (_ : Cell) => ([]:List (W i)))
    (f:=fun i => Units.issue (area i) (p i))
    (fun i t h j => ⟨(size _ _ t j).trans h.length_le,
      fun _ hw => h.subset (assign_ids _ _ _ j _ hw)⟩)
  exact hl.induct hz ht (fun r _ _ hw hh _ => issue (ha.via r) (hp.via r) hh hw)

end
end R65.Stop.Fast
