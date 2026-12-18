import RP.SF85.CostDirect
namespace R85.Parcel.Dispatch
noncomputable section
open Finset
open scoped Classical
variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m n r α β κ f : ℕ}
variable [Fintype E] {rt : Router g a} {act : Action g a} {e d : Receipt g a H}
open Net.Band
variable {l : List (V × V)}


def load (P : Prefix g a H) (B : Finset I) :=
  B.filter fun i => (∀ j : Width,g.walk P.material (g.ask (a i j)).1 (g.ask (a i j)).2) ∧
    ∃ v ∈ H, g.walk P.material (g.ask (a i center)).1 v

def claim (P : Prefix g a H) (B : Finset I) : Prefix g a H where
  material := P.material
  claims := P.claims ∪ load P B
  serve := fun i hi =>
    (mem_union.mp hi).elim (P.serve i) (fun h => (mem_filter.mp h).2.1)
  hold := fun i hi =>
    (mem_union.mp hi).elim (P.hold i) (fun h => (mem_filter.mp h).2.2)

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem claim_ok (hx : Pinned g H P.material x) (hw : witnessed g a B X)
    (hr : ∀ v ∈ X, g.walk P.material x v)
    (hd : Disjoint B P.claims) (u : I → ℚ) :
    (claim P B).claims=P.claims ∪ B ∧ charge u P (claim P B) = -∑ i ∈ B, u i := by
  have he : load P B = B := by
    refine Subset.antisymm (filter_subset _ _) ?_
    intro i hi
    have h1 (j) := hr _ (hw i hi j).1
    have h2 (j) := hr _ (hw i hi j).2
    exact mem_filter.mpr ⟨hi,fun j => g.walk_trans (g.walk_symm (h1 j)) (h2 j),
      hx.push (h1 center) (Subset.refl _)⟩
  simp only [charge,debit,claim,he,sum_union hd.symm,true_and]
  ring

def panel (rt : Router g a) : List (V × V) → Action g a
  | [] => fun _ P => ⟨P,0⟩
  | (x,y)::l => fun H P =>
      let e := rt x y H P
      let d := panel rt l H e.out
      ⟨d.out,e.ticks+d.ticks⟩

theorem panel_ok (hd : Delivers g a L u h q κ rt)
    (hs : ((Y,c),l) ∈ Net.Band.Desk.scripts g univ (jointPrice g q h) n X)
    (hx : Pinned g H P.material x) (hr : ∀ v ∈ X, g.walk P.material x v) :
    let d := panel (joint q h rt) l H P
    X ⊆ Y ∧ Advance P d.out L x x ∧ (∀ v ∈ Y, g.walk d.out.material x v) ∧
    charge u P d.out ≤ c+h*joinsPaid P d.out ∧ Bound P d L κ n := by
  induction n generalizing X P l c with
  | zero =>
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := by simpa [Net.Band.Desk.scripts] using hs
    have ha := Advance.nil P x L
    exact ⟨Subset.refl _,ha,hr,by simp [panel,charge,joinsPaid],Bound.simple ha le_rfl _⟩
  | succ n ih =>
    rw [Net.Band.Desk.scripts,mem_insert,mem_biUnion] at hs
    rcases hs with h'|⟨⟨v,w⟩,_,h'⟩
    · obtain ⟨he,rfl⟩ := Prod.mk.inj h'
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      have ha := Advance.nil P x L
      exact ⟨Subset.refl _,ha,hr,by simp [panel,charge,joinsPaid],
        Bound.simple ha (Nat.zero_le _) _⟩
    split at h'
    next he =>
      obtain ⟨⟨⟨T,r⟩,l'⟩,hj,hj'⟩ := mem_image.mp h'
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := by simpa [Net.Band.Desk.prefixArc] using hj'
      let Q := (joint q h rt v w H P).out
      have h1 := hr v he.1
      obtain ⟨h2,h3,h4⟩ := joint_ok hd ((Net.Band.Desk.can_test g univ v w).mp he.2)
        (hx.push h1 (Subset.refl _))
      have h5 : Advance P Q L x x := ⟨h2.sub,h2.keep,h2.only,g.walk_self _ _⟩
      have h6 : ∀ z ∈ insert w X, g.walk Q.material x z := by
        intro z hz
        rcases mem_insert.mp hz with rfl|hh
        · exact g.walk_trans (g.lift_walk h1 h2.sub) h2.path
        exact g.lift_walk (hr _ hh) h2.sub
      obtain ⟨h7,h8,h9,h10,h11⟩ := ih hj (h5.pin hx) h6
      refine ⟨(subset_insert _ _).trans h7,h5.next h8,h9,?_,?_⟩
      · rw [← charge_add _ _ Q _,← joins_add _ Q _]
        change charge _ _ Q ≤ _ + h*joinsPaid _ Q at h3
        dsimp only [panel]
        linarith only [h3,h10]
      · rw [Nat.add_comm n 1]
        exact h4.next h11
    next => simp at h'
end
end R85.Parcel.Dispatch

