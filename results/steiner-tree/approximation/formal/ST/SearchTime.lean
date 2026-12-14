import ST.MenuTime
/-! Machine cost of local search. The complete menu is polynomially
sized for fixed Q. Every intermediate state is encoded by a subset. -/
namespace ST.Time.Known
open KSum BT

variable {Γ : Scope} {V E : Γ.I → Type} [∀ i, Enc (V i)] [∀ i, Enc (E i)]
    [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)]
    [∀ i, Fintype (V i)] {g : ∀ i, Problem (V i) (E i)}
    {Q : Type} [DecidableEq Q] [Fintype Q] [Enc Q] {s : ∀ i, State (V i) (E i)}

theorem candidates (d : Known Γ g) (p : Q) (hs : Fast Γ s) :
    Fast Γ (fun i => (g i).candidates Q (s i)) :=
  (neighbors (d.menu p) hs (Fintype.card Q)).setFilterBool
    (fun i => Structure.check (g i).terms)
    (fun u _ hx _ => check (d.ts.toFinset.via u) hx)

theorem best (d : Known Γ g) (p : Q) (hs : Fast Γ s) :
    Fast Γ (fun i => (g i).best Q (s i)) :=
  (d.candidates p hs).setList.choose hs (fun _ => Structure.energy)
    (fun _ _ hx _ => energy hx)

theorem step (d : Known Γ g) (p : Q) (hs : Fast Γ s) :
    Fast Γ (fun i => (g i).step Q (s i)) := by
  have t := d.best p hs
  have q := ((billed hs).qdiv (Fast.const 1000000)).qdiv
    (d.ts.toFinset.card.nsub (Fast.const 1)).cast
  exact Fast.ite (((energy hs).qsub (energy t)).qle q) hs t

theorem result (d : Known Γ g) (p : Q) :
    Fast Γ (fun i => (g i).result Q) := by
  let S := fun i => (g i).iterate Q
  let N := fun i => (g i).fuel
  have nf : Fast Γ N := (Fast.const 2000000).nmul (d.ts.toFinset.card.nsub (Fast.const 1))
  have nsmall : BT.Small Γ N :=
    (d.ts.toFinset.cardBound.scale 2000000).mono fun i =>
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have all := d.menu p
  have bound : Fast.IterBound Γ N S :=
    ⟨_,all.space,fun i n _ => size_subset ((g i).iterate_sub Q n)⟩
  refine nf.iter nsmall S (d.initial.inter all) bound ?_
  intro Δ u j _ _ hi
  exact (d.via u).step p hi

theorem solve (d : Known Γ g) (p : Q) :
    Fast Γ (fun i => (g i).solve Q) := by
  have t := d.ts.toFinset
  have init := (MoveTime.recover d.graph t (Fast.const 1) d.es).isSome
  have h := opened (d.result p)
  have solution := MoveTime.recover d.graph t (Fast.const 1) h.setList
  exact Fast.ite (t.card.nle (Fast.const 1)) Fast.nil.some (init.cond solution Fast.none)
end ST.Time.Known
