import Steiner.ColorTables
import Steiner.Serialization

/-!
# Computing the actual component-search ledger

A route table is a finite function on the whole ordered-pair domain.
Its inactive entries are represented too. Both the value of a single
share and the full table are computed from the physical ID list.
-/

namespace KSum.BT.MoveTime

variable {Γ : Scope} {V E : Γ.I → Type}
    [∀ i, Enc (V i)] [∀ i, Enc (E i)] [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)]
    [∀ i, Fintype (V i)] {G : ∀ i, Network (V i) (E i)} {c : ∀ i, E i → ℚ}
    {es : ∀ i, List (E i)} {z : ∀ i, Move.State (V i) (E i)} {h : Γ.I → ℕ}
    {j : ∀ i, V i × V i} {e : ∀ i, E i}

theorem users (hz : Fast Γ z) (he : Fast Γ e) :
    Fast Γ (fun i => tags (z i).1.toFinset (fun j => ((z i).2 j).toFinset) (e i)) := by
  refine hz.fst.toFinset.setFilter (fun i j => e i ∈ ((z i).2 j).toFinset) ?_
  intro Δ u x hx _
  exact ((hz.snd.via u).lookup hx).toFinset.setMem (he.via u)

theorem shares (gd : GraphData Γ G c) (he : Fast Γ es) (hz : Fast Γ z) (hj : Fast Γ j) :
    Fast Γ (fun i => Move.shares (es i) (c i) (z i) (j i)) := by
  unfold Move.shares
  refine he.toFinset.sum _ ?_
  intro Δ u a ha _
  have load := users (hz.via u) ha
  exact Fast.ite (load.setMem (hj.via u)) ((gd.price u a ha).qdiv load.card.cast) (Fast.const 0)

theorem sharesTable (gd : GraphData Γ G c) (he : Fast Γ es)
    (hv : Fast Γ (fun i => (Finset.univ : Finset (V i)))) (hz : Fast Γ z) :
    Fast Γ (fun i => Move.shares (es i) (c i) (z i)) :=
  (hv.domProd hv).tabulate _ fun u _ hj => shares (gd.via u) (he.via u) (hz.via u) hj

theorem energy (gd : GraphData Γ G c) (he : Fast Γ es) (hz : Fast Γ z) :
    Fast Γ (fun i => Move.energy (es i) (c i) (z i)) := by
  unfold Move.energy
  refine he.toFinset.sum _ ?_
  intro Δ u a ha _
  have load := users (hz.via u) ha
  exact (gd.price u a ha).qmul (load.card.harmonic load.cardBound)

variable {S : ∀ i, List (V i × V i)} {w : ∀ i, V i × V i → ℚ}
    {t : Γ.I → ℚ} {x : ∀ i, V i}

theorem toll (hh : Fast Γ h) (hs : Fast Γ S) (hw : Fast Γ w) :
    Fast Γ (fun i => Cert.toll (h i) (S i) (w i)) := by
  have total := hs.toFinset.sum w (fun u _ hj _ => (hw.via u).lookup hj)
  exact total.qdiv (hh.cast.qmul hs.toFinset.card.cast)

theorem part (hs : Fast Γ S) (hw : Fast Γ w) (ht : Fast Γ t) (hx : Fast Γ x) :
    Fast Γ (fun i => Cert.part (S i) (w i) (t i) (x i)) := by
  have cut := hs.filter (fun i j => decide (w i j < t i))
    (fun u _ hj _ => ((hw.via u).lookup hj).qlt (ht.via u))
  exact ((GraphData.pairsZero Γ V).mergers cut).label hx

theorem rowAt {d : ∀ i, Fin (2^h i * h i)}
    (gd : GraphData Γ G c) (he : Fast Γ es) (hz : Fast Γ z)
    (hh : Fast Γ h) (sh : Small Γ h) (hj : Fast Γ j) (hd : Fast Γ d) (hx : Fast Γ x) :
    Fast Γ (fun i => Best.rows (es i) (c i) (h i) (z i) (j i) (d i) (x i)) := by
  have scale := shares gd he hz hj
  have count := (hh.pow2 sh).nmul hh
  have ht : Fast Γ (fun i => Grid.point (Move.shares (es i) (c i) (z i) (j i))
      (2^h i * h i) (d i)) :=
    (scale.qmul (hd.val.cast.qadd (Fast.const 1))).qdiv count.cast
  have cut := hz.fst.filter
    (fun i r => decide (Move.shares (es i) (c i) (z i) r <
      Grid.point (Move.shares (es i) (c i) (z i) (j i)) (2^h i * h i) (d i)))
    (fun u _ hr _ => (shares (gd.via u) (he.via u) (hz.via u) hr).qlt (ht.via u))
  exact ((GraphData.pairsZero Γ V).mergers cut).label hx

theorem rows (gd : GraphData Γ G c) (he : Fast Γ es)
    (hv : Fast Γ (fun i => (Finset.univ : Finset (V i)))) (hz : Fast Γ z)
    (hh : Fast Γ h) (sh : Small Γ h) (sm : Small Γ (fun i => 2^h i * h i))
    (hj : Fast Γ j) :
    Fast Γ (fun i => Best.rows (es i) (c i) (h i) (z i) (j i)) := by
  have m := (hh.pow2 sh).nmul hh
  refine (m.domFin sm).tabulate _ ?_
  intro Δ u d hd
  refine (hv.via u).tabulate _ ?_
  intro Θ v x hx
  let w := u.comp v
  exact rowAt (gd.via w) (he.via w) (hz.via w)
    (hh.via w) (sh.down w) (hj.via w) (hd.via v) hx

end KSum.BT.MoveTime

namespace KSum.BT.GraphData
open Colors PerfectHash Precision
variable {Γ : Scope} {V E : Γ.I → Type} [∀ i, Enc (V i)] [∀ i, Enc (E i)]
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {G : ∀ i, Network (V i) (E i)} {c : ∀ i, E i → ℚ} {es : ∀ i, List (E i)}
    {vs ts : ∀ i, List (V i)} {h : Γ.I → ℕ}

theorem colorMenu (g : GraphData Γ G c)
    (dv : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    (he : Fast Γ es) (hv : Fast Γ vs) (ht : Fast Γ ts) (hh : Fast Γ h) (sh : Budget Γ h)
    {row : ∀ i, Fin (Precision.width (h i)) → V i → V i} (fr : Fast Γ row) :
    Fast Γ (fun i => Colors.menu (G i) (es i) (c i) (vs i) (ts i)
      (h i) (Precision.width (h i)) (row i)) := by
  have width := sh.getWidth hh
  have bins := sh.getBins hh
  have palette := width.colorVectors bins sh.widthBound sh.binsBound
    (fun _ => Nat.succ_pos _) sh.paletteBound
  have maps := Fast.hashFamily (k := fun i => Colors.budget (h i) (Precision.width (h i)))
    (hv.length.nadd (Fast.const 1)) (hv.listLength.plus 1) bins sh.binsBound
  unfold Colors.menu
  apply maps.flatMap
  intro Δ u slope hs _
  have code := Fast.colorCode (dv.via u) (hv.via u) (width.via u) (sh.widthBound.down u)
    (fr.via u) hs
  refine (g.via u).layouts (dv.via u) (he.via u) (hv.via u) (ht.via u) code
    (palette.via u) (hh.via u) (sh.height.via u) ?_
  refine (sh.tablesBound.down u).mono fun i => ?_
  rw [vectors_length]; exact le_rfl

variable [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]

theorem offers (g : GraphData Γ G c)
    (dv : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    (de : Fast Γ (fun i => (Finset.univ : Finset (E i))))
    (he : Fast Γ es) (hv : Fast Γ vs) (ht : Fast Γ ts) (hh : Fast Γ h) (sh : Budget Γ h)
    {z : ∀ i, Move.State (V i) (E i)} (hz : Fast Γ z) :
    Fast Γ (fun i => Best.offers (G i) (es i) (c i) (vs i) (ts i) (h i) (z i)) := by
  unfold Best.offers
  apply hz.fst.flatMap
  intro Δ u j hj _
  have row := MoveTime.rows (g.via u) (he.via u) (dv.via u) (hz.via u) (hh.via u)
    (sh.height.levels.down u) (sh.widthBound.down u) hj
  have menu := (g.via u).colorMenu (dv.via u) (he.via u) (hv.via u) (ht.via u)
    (hh.via u) (sh.via u) row
  apply menu.flatMap
  intro Θ v a ha ma
  let w := u.comp v
  refine (g.via w).generate (dv.via w) (de.via w) (he.via w) ha (sh.height.via w) ?_
  intro i
  obtain ⟨t,_,e,hb,_⟩ := Colors.sound _ _ _ _ _ _ _ _ (ma i)
  exact (congrArg BTree.Shape.height e.symm).le.trans ((BTree.shape_height t).le.trans hb)

end KSum.BT.GraphData

/-!
# Initial tree, deterministic exchanges, and selection of the best offer

The code computes the same stable order on ties and installs a total
table, including empty routes outside the active list.
-/

namespace KSum.BT.MoveTime

private theorem install_lookup {V E : Type} [DecidableEq V] [DecidableEq E]
    (z u : Move.State V E) (R B : List (V × V)) (j : V × V) :
    (Move.install z u R B).2 j =
      if j ∈ (R++B).dedup then (if j ∈ B.toFinset then u.2 j else z.2 j).dedup else [] := by
  unfold Move.install
  dsimp only
  generalize (R++B).dedup = l
  induction l with
  | nil => simp only [List.not_mem_nil,ite_false]; rfl
  | cons a l ih =>
    rw [List.map_cons]
    change (if a = j then (if a ∈ B.toFinset then u.2 a else z.2 a).dedup else _) = _
    by_cases h : a = j
    · subst a
      simp
    · simpa [h, Ne.symm h] using ih

variable {Γ : Scope} {V E : Γ.I → Type}
    [∀ i, Enc (V i)] [∀ i, Enc (E i)]
    {G : ∀ i, Network (V i) (E i)} {c : ∀ i, E i → ℚ}
    {es : ∀ i, List (E i)} {z y : ∀ i, Move.State (V i) (E i)}
    {vs ts : ∀ i, List (V i)} {k h : Γ.I → ℕ} {T : ∀ i, Finset (V i)}
    {R B : ∀ i, List (V i × V i)} {w : ∀ i, V i × V i → ℚ}

theorem order (l : Fast Γ R)
    (key : ∀ {Δ : Scope} (u : Sub Δ Γ) (x : ∀ i, V (u i) × V (u i)),
      Fast Δ x → Fast Δ (fun i => w (u i) (x i))) :
    Fast Γ (fun i => Kruskal.order (w i) (R i)) := by
  refine l.mergeSort (fun i x y => decide (w i y ≤ w i x))
    (fun u x y hx hy _ _ => (key u y hy).qle (key u x hx)) ?_ ?_
  · intro i x _ y _ a _ u v
    exact decide_eq_true ((of_decide_eq_true v).trans (of_decide_eq_true u))
  · intro i x _ y _
    exact Bool.or_eq_true_iff.mpr ((le_total (w i y) (w i x)).imp decide_eq_true decide_eq_true)

variable [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)] [∀ i, Fintype (V i)]

omit [∀ i, DecidableEq (E i)] in
theorem allowed (gd : GraphData Γ G c) (ht : Fast Γ T) (hz : Fast Γ z) :
    Fast Γ (fun i => Move.allowed (G i) (T i) (z i)) := by
  unfold Move.allowed
  refine hz.fst.all _ ?_
  intro Δ u j hj _
  have left := (ht.via u).setMem hj.fst
  have right := (ht.via u).setMem hj.snd
  exact (left.decideAnd right).band
    ((gd.via u).labelEq ((hz.snd.via u).lookup hj) hj.fst hj.snd)

theorem install (hv : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    (hz : Fast Γ z) (hy : Fast Γ y) (hr : Fast Γ R) (hb : Fast Γ B) :
    Fast Γ (fun i => Move.install (z i) (y i) (R i) (B i)) := by
  have keys := (hr.append hb).dedup
  refine keys.pair ((hv.domProd hv).tabulate (fun i => (Move.install (z i) (y i) (R i) (B i)).2) ?_)
  intro Δ u j hj
  have route := Fast.ite ((hb.toFinset.via u).setMem hj)
    ((hy.snd.via u).lookup hj) ((hz.snd.via u).lookup hj)
  exact (Fast.ite ((keys.via u).mem hj) route.dedup Fast.nil).congr
    fun _ => (install_lookup ..).symm

theorem pick (gd : GraphData Γ G c) (he : Fast Γ es) (ht : Fast Γ T) (hk : Fast Γ k)
    (hz : Fast Γ z) (hy : Fast Γ y) :
    Fast Γ (fun i => Move.pick (es i) (c i) (T i) (k i) (z i) (y i)) := by
  have cap := ht.card.nsub hk
  have sort := order (w := fun i => Move.shares (es i) (c i) (z i)) hz.fst
    (fun u _ hj => shares (gd.via u) (he.via u) (hz.via u) hj)
  have b := (GraphData.pairsZero Γ V).scan cap Fast.nil hy.fst
  exact ((GraphData.pairsZero Γ V).scan cap b sort).pair b

theorem step (gd : GraphData Γ G c) (he : Fast Γ es)
    (hv : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    (ht : Fast Γ T) (hk : Fast Γ k) (hz : Fast Γ z) (hy : Fast Γ y) :
    Fast Γ (fun i => Move.step (G i) (es i) (c i) (T i) (k i) (z i) (y i)) := by
  have pair := pick gd he ht hk hz hy
  exact (allowed gd ht hy).cond (install hv hz hy pair.fst pair.snd) hz

omit [∀ i, DecidableEq (E i)] in
theorem initial (gd : GraphData Γ G c) (he : Fast Γ es)
    (hv : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    (ht : Fast Γ ts) (hk : Fast Γ k) :
    Fast Γ (fun i => Init.run (G i) (es i) (c i) (ts i) (k i)) := by
  have pool : Fast Γ (fun i => Init.pool (G i) (es i) (c i) (ts i)) := by
    unfold Init.pool
    exact (ht.product ht).filter _ fun u _ hj _ =>
      ((gd.via u).shortest (he.via u) hj.fst hj.snd).isSome
  have quoteAt {Δ : Scope} (u : Sub Δ Γ) (j : ∀ i, V (u i) × V (u i)) (hj : Fast Δ j) :
      Fast Δ (fun i => Init.quote (G (u i)) (es (u i)) (c (u i)) (j i)) :=
    ((gd.via u).shortest (he.via u) hj.fst hj.snd).getD ((Fast.const 0).pair Fast.nil)
  have sorted := order (w := fun i => Init.weight (G i) (es i) (c i)) pool
    (fun u j hj => (quoteAt u j hj).fst)
  have forest := (GraphData.pairsZero Γ V).scan (ht.toFinset.card.nsub hk) Fast.nil sorted
  exact forest.dedup.pair ((hv.domProd hv).tabulate
    (fun i j => (Init.quote (G i) (es i) (c i) j).2)
    (fun u j hj => (quoteAt u j hj).snd))

theorem best (gd : GraphData Γ G c) (he : Fast Γ es)
    (hv : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    (ht : Fast Γ ts) (hk : Fast Γ k) (hz : Fast Γ z)
    (off : Fast Γ (fun i => Best.offers (G i) (es i) (c i) (vs i) (ts i) (h i) (z i))) :
    Fast Γ (fun i => Best.run (G i) (es i) (c i) (vs i) (ts i) (k i) (h i) (z i)) := by
  have moves := off.map (fun i => Move.step (G i) (es i) (c i) (ts i).toFinset (k i) (z i))
    (fun u _ hy _ => step (gd.via u) (he.via u) (hv.via u) (ht.toFinset.via u)
      (hk.via u) (hz.via u) hy)
  exact moves.choose hz (fun i => Move.energy (es i) (c i))
    (fun u _ hx _ => energy (gd.via u) (he.via u) hx)

end KSum.BT.MoveTime

/-!
# Iterating the actual component-search transition

The early-stop test fixes the state for all subsequent calls. Thus a
prefix of the original recursion can be extended at the end by one
computed transition. This makes the same state available to an indexed
loop with an explicit bound on the entire table of routes.
-/

namespace KSum.BT.MoveTime

section Fixed
variable {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : Network V E) (es : List E) (c : E → ℚ) (vs ts : List V) (k h : ℕ)

def advance (z : Move.State V E) :=
  let value := Move.energy es c z
  let fee := Cert.toll h z.1 (Move.shares es c z)
  if value ≤ fee then z else
    let y := Best.run G es c vs ts k h z
    if value - Move.energy es c y ≤ fee then z else y

theorem last (n : ℕ) (z : Move.State V E) :
    Loop.iterate G es c vs ts k h (n+1) z =
      advance G es c vs ts k h (Loop.iterate G es c vs ts k h n z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [Loop.iterate]
    conv_rhs => arg -1; rw [Loop.iterate]
    dsimp only
    split
    · rename_i hstop
      simp only [advance, ite_eq_left hstop]
    · rename_i hgo
      split
      · rename_i hstop
        simp only [advance, ite_eq_right hgo, ite_eq_left hstop]
      · exact ih _

def cap (v e d : ℕ) :=
  2 + (v * (2 + v) + 2) + (v * (2 + (2 + v + (d * (2 + e) + 2))) + 2)

omit [DecidableEq E] in
theorem state_size [Enc V] [Enc E] [Fintype V] [Fintype E]
    {z : Move.State V E} (hb : Loop.bounded es z) :
    size z ≤ cap (size (Finset.univ : Finset (V × V))) (size (Finset.univ : Finset E))
      es.length := by
  let A := (Finset.univ : Finset (V × V))
  let B := (Finset.univ : Finset E)
  have len : z.1.length ≤ size A := by
    rw [← List.toFinset_card_of_nodup hb.1]
    exact (Finset.card_le_card (Finset.subset_univ _)).trans (size_card _)
  have left : size z.1 ≤ size A * (2 + size A) + 2 :=
    (size_list _ _ (fun j _ => size_univ j)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _)
  have route (j) : size (z.2 j) ≤ es.length * (2 + size B) + 2 :=
    (size_list _ _ (fun e _ => size_univ e)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hb.2 j)) _)
  rw [← Prod.eta z, size_pair]
  exact Nat.add_le_add (Nat.add_le_add_left left _) (size_function _ _ route)

end Fixed

variable {Γ : Scope} {V E : Γ.I → Type}
    [∀ i, Enc (V i)] [∀ i, Enc (E i)] [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)]
    [∀ i, Fintype (V i)] {G : ∀ i, Network (V i) (E i)} {c : ∀ i, E i → ℚ}
    {es : ∀ i, List (E i)} {z : ∀ i, Move.State (V i) (E i)}
    {vs ts : ∀ i, List (V i)} {k h : Γ.I → ℕ}

theorem advance_fast (gd : GraphData Γ G c) (he : Fast Γ es)
    (hv : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    (ht : Fast Γ ts) (hk : Fast Γ k) (hh : Fast Γ h) (hz : Fast Γ z)
    (off : Fast Γ (fun i => Best.offers (G i) (es i) (c i) (vs i) (ts i) (h i) (z i))) :
    Fast Γ (fun i => advance (G i) (es i) (c i) (vs i) (ts i) (k i) (h i) (z i)) := by
  have v := energy gd he hz
  have t := toll hh hz.fst (sharesTable gd he hv hz)
  have next := best gd he hv ht hk hz off
  exact Fast.ite (v.qle t) hz
    (Fast.ite ((v.qsub (energy gd he next)).qle t) hz next)

theorem cap_poly {v e d : Γ.I → ℕ} (hv : Small Γ v) (he : Small Γ e) (hd : Small Γ d) :
    Small Γ (fun i => cap (v i) (e i) (d i)) := by
  have path := (hd.mul ((Poly.const 2).add he)).plus 2
  have left := (hv.mul ((Poly.const 2).add hv)).plus 2
  have right := (hv.mul ((Poly.const 2).add (((Poly.const 2).add hv).add path))).plus 2
  exact ((Poly.const 2).add left).add right

variable [∀ i, Fintype (E i)]

/-- The one supplied subroutine is uniform generation of offers on any
computed state in a substituted scope. It is not a stationarity test. -/
theorem loop (gd : GraphData Γ G c) (he : Fast Γ es)
    (hv : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    (eu : Fast Γ (fun i => (Finset.univ : Finset (E i))))
    (ht : Fast Γ ts) (hk : Fast Γ k) (hh : Fast Γ h) (sh : Small Γ h)
    (all : ∀ i e, e ∈ es i)
    (offers : ∀ {Δ : Scope} (u : Sub Δ Γ) (s : ∀ i, Move.State (V (u i)) (E (u i))),
      Fast Δ s → Fast Δ (fun i => Best.offers (G (u i)) (es (u i)) (c (u i))
        (vs (u i)) (ts (u i)) (h (u i)) (s i))) :
    Fast Γ (fun i => Loop.run (G i) (es i) (c i) (vs i) (ts i) (k i) (h i)) := by
  let fuel := fun i => h i * ((ts i).toFinset.card - k i) + 1
  let states := fun i n => Loop.iterate (G i) (es i) (c i) (vs i) (ts i) (k i) (h i) n
    (Init.run (G i) (es i) (c i) (ts i) (k i))
  have hf : Fast Γ fuel :=
    (hh.nmul (ht.toFinset.card.nsub hk)).nadd (Fast.const 1)
  have sf : Small Γ fuel := (sh.mul ht.toFinset.cardBound).plus 1 |>.mono
    (fun i => Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)
  have space : Fast.IterBound Γ fuel states := by
    refine ⟨_, cap_poly (hv.domProd hv).space eu.space he.listLength, ?_⟩
    intro i n _
    exact state_size (es i) (Loop.iterate_bounded _ _ _ _ _ _ _ (all i) n)
  refine hf.iter sf states (initial gd he hv ht hk) space ?_
  intro Δ u j _ _ prev
  have generated := offers u _ prev
  exact (advance_fast (gd.via u) (he.via u) (hv.via u) (ht.via u) (hk.via u)
    (hh.via u) prev generated).congr fun _ => (last ..).symm

end KSum.BT.MoveTime

/-!
# Physical recovery and rejection

The deletion worklist is held fixed. Its evolving support is always a
sublist of the original support, so every prefix has a checked space
bound, including calls made on infeasible instances.
-/

namespace KSum.BT.MoveTime

variable {Γ : Scope} {V E : Γ.I → Type}
    [∀ i, Enc (V i)] [∀ i, Enc (E i)] [∀ i, DecidableEq (V i)]
    {G : ∀ i, Network (V i) (E i)} {c : ∀ i, E i → ℚ}
    {T : ∀ i, Finset (V i)} {k : Γ.I → ℕ} {es work : ∀ i, List (E i)}

theorem count (gd : GraphData Γ G c) (ht : Fast Γ T) (he : Fast Γ es) :
    Fast Γ (fun i => Decode.count (G i) (T i) (es i)) := by
  have m := gd.mergers he
  exact (ht.image (fun i => Kruskal.label (Kruskal.mergers (G i) (es i)))
    (fun u _ hx _ => (m.via u).label hx)).card

variable [∀ i, DecidableEq (E i)]

theorem trim (gd : GraphData Γ G c) (ht : Fast Γ T) (hk : Fast Γ k)
    (hw : Fast Γ work) (he : Fast Γ es) :
    Fast Γ (fun i => Decode.trim (G i) (T i) (k i) (work i) (es i)) := by
  let remove := fun i (l : List (E i)) (e : E i) =>
    let z := Decode.without e l
    if Decode.count (G i) (T i) z ≤ k i then z else l
  have eq (i) (q l : List (E i)) :
      q.foldl (remove i) l = Decode.trim (G i) (T i) (k i) q l := by
    induction q generalizing l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons, ih, Decode.trim]
      dsimp only [remove]
      split <;> rfl
  have sub (i) (q l : List (E i)) : (q.foldl (remove i) l).Sublist l := by
    induction q generalizing l with
    | nil => exact List.Sublist.refl _
    | cons x xs ih =>
      rw [List.foldl_cons]
      refine (ih _).trans ?_
      dsimp only [remove]
      split
      · exact List.filter_sublist
      · exact List.Sublist.refl _
  have cap : Fast.PrefixBound Γ work es remove :=
    ⟨_, he.space, fun i s _ => size_sublist (sub i s _)⟩
  refine (hw.foldl he remove cap ?_).congr fun i => eq i _ _
  intro Δ u a e ha hx _ _
  have drop : Fast Δ (fun i => Decode.without (e i) (a i)) :=
    ha.filter (fun i j => decide (j ≠ e i)) (fun v _ hj _ => (hj.eq (hx.via v)).decideNot)
  exact Fast.ite ((count (gd.via u) (ht.via u) drop).nle (hk.via u)) drop ha

theorem recover (gd : GraphData Γ G c) (ht : Fast Γ T) (hk : Fast Γ k) (he : Fast Γ es) :
    Fast Γ (fun i => Decode.recover (G i) (T i) (k i) (es i)) := by
  have ok := (hk.nle ht.card).decideAnd ((count gd ht he).nle hk)
  have f := (gd.scan (he.length.nadd (Fast.const 1)) Fast.nil he).dedup
  exact Fast.ite ok (trim gd ht hk f f).some Fast.none

theorem expand [∀ i, Fintype (V i)] {z : ∀ i, Move.State (V i) (E i)}
    (gd : GraphData Γ G c) (ht : Fast Γ T) (hk : Fast Γ k) (hz : Fast Γ z) :
    Fast Γ (fun i => Decode.expandRecover (G i) (T i) (k i) (z i).1 (z i).2) := by
  have used := hz.fst.flatMap (fun i => (z i).2) (fun u _ hj _ => (hz.snd.via u).lookup hj)
  exact recover gd ht hk used.dedup

end KSum.BT.MoveTime

/-!
# Computing the finite dual certificate

All masses and the value are rational. The price below a level uses
a strict filter, with the empty maximum equal to zero. The row vector
is materialized in the supplied terminal order rather than tabulating
the function of arbitrary rational thresholds.
-/

namespace KSum.BT.MoveTime

variable {Γ : Scope} {h k : Γ.I → ℕ} {t : Γ.I → ℚ}

theorem coefficient (hh : Fast Γ h) (sh : Small Γ h) :
    Fast Γ (fun i => Anchor.coefficient (h i)) := by
  let term := fun j : ℕ => (1/2 : ℚ)^j / ((j+1 : ℕ) : ℚ)
  have eq (n : ℕ) : ((List.range n).map term).sum = Anchor.coefficient n := by
    induction n with
    | zero => simp [Anchor.coefficient]
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Anchor.coefficient]
      simp [term]
  refine ((hh.range sh).sumMap (fun _ => term) ?_).congr fun _ => eq _
  intro Δ u j hj hjr
  have sj : Small Δ j := (sh.down u).mono fun i => (List.mem_range.mp (hjr i)).le
  have pow : Fast Δ (fun i => (1/2 : ℚ)^(j i)) := by
    apply ((Fast.const (1 : ℚ)).qdiv (hj.pow2 sj).cast).congr
    intro i
    simp [one_div]
  exact pow.qdiv (hj.nadd (Fast.const 1)).cast

theorem factor (hh : Fast Γ h) (sh : Small Γ h) : Fast Γ (fun i => Cert.factor (h i)) := by
  have one := Fast.const (Γ := Γ) (1 : ℚ)
  have inv := one.qdiv hh.cast
  exact (one.qsub inv).qdiv ((coefficient hh sh).qmul (one.qadd inv))

private theorem previous (s : Finset ℚ) :
    ((canonical s).argmax id).getD 0 = if h : s.Nonempty then s.max' h else 0 := by
  cases he : (canonical s).argmax id with
  | none =>
    have hz := List.argmax_eq_none.mp he
    split
    · rename_i hs
      obtain ⟨x,hx⟩ := hs
      have m := mem_canonical.mpr hx
      rw [hz] at m
      contradiction
    · rfl
  | some x =>
    obtain ⟨hm,hmax,_⟩ := List.argmax_eq_some_iff.mp he
    have hx := mem_canonical.mp hm
    split
    · rename_i h
      exact le_antisymm (Finset.le_max' s x hx)
        (Finset.max'_le _ h x (fun y hy => hmax y (mem_canonical.mpr hy)))
    · rename_i h
      exact (h ⟨x,hx⟩).elim

theorem width_fast {U : Γ.I → Finset ℚ} (hu : Fast Γ U) (ht : Fast Γ t) :
    Fast Γ (fun i => width (U i) (t i)) := by
  have cut := hu.setFilter (fun i x => x < t i) fun u _ hx _ => hx.qlt (ht.via u)
  have lo := (cut.setList.argmax (fun _ => id) (fun _ _ hx _ => hx)).getD (Fast.const 0)
  have base : Fast Γ (fun i => lower (U i) (t i)) := lo.congr fun _ => previous _
  exact ht.qsub base

variable {V : Γ.I → Type} [∀ i, Enc (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Fintype (V i)] {S : ∀ i, List (V i × V i)} {w : ∀ i, V i × V i → ℚ}
    {ts : ∀ i, List (V i)} {T : ∀ i, Finset (V i)}

theorem shaved (hv : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    (hh : Fast Γ h) (hs : Fast Γ S) (hw : Fast Γ w) :
    Fast Γ (fun i => Cert.shave (w i) (Cert.removeLen (h i) (S i) (w i))) := by
  have one := Fast.const (Γ := Γ) (1 : ℚ)
  have mu := (toll hh hs hw).qdiv (one.qsub (one.qdiv hh.cast))
  refine (hv.domProd hv).tabulate _ ?_
  intro Δ u j hj
  have x := ((hw.via u).lookup hj).qsub (mu.via u)
  exact (Fast.ite (x.qle (Fast.const 0)) (Fast.const 0) x).congr
    fun i => (max_def _ _).symm

theorem levels (hv : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    (hh : Fast Γ h) (hs : Fast Γ S) (hw : Fast Γ w) :
    Fast Γ (fun i => (Cert.build (h i) (S i) (w i)).levels) := by
  have prices := shaved hv hh hs hw
  have q := hs.map (fun i => Cert.shave (w i) (Cert.removeLen (h i) (S i) (w i)))
    (fun u _ hj _ => (prices.via u).lookup hj)
  refine q.dedup.mergeSort (fun _ x y => decide (x ≤ y))
    (fun _ _ _ hx hy _ _ => hx.qle hy) ?_ ?_
  · intro _ _ _ _ _ _ _ a b
    exact decide_eq_true ((of_decide_eq_true a).trans (of_decide_eq_true b))
  · intro _ x _ y _
    exact Bool.or_eq_true_iff.mpr ((le_total x y).imp decide_eq_true decide_eq_true)

theorem mass (hv : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    (hh : Fast Γ h) (sh : Small Γ h) (hs : Fast Γ S) (hw : Fast Γ w) (ht : Fast Γ t) :
    Fast Γ (fun i => (Cert.build (h i) (S i) (w i)).mass (t i)) := by
  have prices := shaved hv hh hs hw
  have lens := hs.toFinset.image
    (fun i => Cert.shave (w i) (Cert.removeLen (h i) (S i) (w i)))
    (fun u _ hj _ => (prices.via u).lookup hj)
  exact (factor hh sh).qmul (width_fast lens ht)

theorem records (hv : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    (hh : Fast Γ h) (sh : Small Γ h) (hs : Fast Γ S) (hw : Fast Γ w) (ht : Fast Γ ts) :
    Fast Γ (fun i => (Cert.build (h i) (S i) (w i)).records (ts i)) := by
  have prices := shaved hv hh hs hw
  unfold Cert.Chain.records
  refine (levels hv hh hs hw).map _ ?_
  intro Δ u t step _
  refine (mass (hv.via u) (hh.via u) (sh.down u) (hs.via u) (hw.via u) step).pair
    ((ht.via u).map _ ?_)
  intro Θ v _ hx _
  exact part (hs.via (u.comp v)) (prices.via (u.comp v)) (step.via v) hx

theorem value (hv : Fast Γ (fun i => (Finset.univ : Finset (V i))))
    (hh : Fast Γ h) (sh : Small Γ h) (hs : Fast Γ S) (hw : Fast Γ w)
    (ht : Fast Γ T) (hk : Fast Γ k) :
    Fast Γ (fun i => (Cert.build (h i) (S i) (w i)).valueQ (T i) (k i)) := by
  have prices := shaved hv hh hs hw
  unfold Cert.Chain.valueQ
  refine (levels hv hh hs hw).toFinset.sum _ ?_
  intro Δ u t step _
  have blocks := (ht.via u).image
    (fun i => (Cert.build (h (u i)) (S (u i)) (w (u i))).row (t i))
    (fun v _ hx _ => part (hs.via (u.comp v)) (prices.via (u.comp v)) (step.via v) hx)
  exact (mass (hv.via u) (hh.via u) (sh.down u) (hs.via u) (hw.via u) step).qmul
    (blocks.card.nsub (hk.via u)).cast

end KSum.BT.MoveTime

/-!
# From actual K1 states to the complete public output

The remaining argument in payload is the uniform program for generation
of the concrete offer list. All tests and exchanges, including the empty
or infeasible cases, are computed here from the public input word.
-/

namespace KSum.BT.MoveTime

variable {Γ : Scope}

theorem height {a b : Γ.I → ℕ} (ha : Fast Γ a) (hb : Fast Γ b) :
    Fast Γ (fun i => horizon (a i) (b i)) :=
  ((((Fast.const 8).nmul hb).nsub (Fast.const 1)).ndiv ha).nadd (Fast.const 1)

abbrev H (g : Wire.Instance) := horizon (Wire.epsNum g) (Wire.epsDen g)
abbrev State (g : Wire.Instance) := Move.State (Fin g.1) (Fin g.2.1.length)

def finalState (g : Wire.Instance) : State g :=
  Loop.run (Wire.graph g) (Wire.edges g) (Wire.price g) (Wire.vertices g)
    (Wire.terminals g) (Wire.quota g) (H g)

def Menus (Γ : Scope) (g : Γ.I → Wire.Instance) : Prop :=
  ∀ {Δ : Scope} (u : Sub Δ Γ) (z : ∀ i, State (g (u i))),
    Fast Δ z → Fast Δ (fun i => Best.offers (Wire.graph (g (u i))) (Wire.edges (g (u i)))
      (Wire.price (g (u i))) (Wire.vertices (g (u i))) (Wire.terminals (g (u i)))
      (H (g (u i))) (z i))

variable {g : Γ.I → Wire.Instance}

theorem finish (d : Words.KFields Γ g) (sh : Small Γ (fun i => H (g i)))
    (hz : Fast Γ (fun i => finalState (g i))) : Fast Γ (fun i => Words.kPayload (g i)) := by
  have hv := d.vertices.domain (fun _ x => List.mem_finRange x)
  have hh := height d.epsNum d.epsDen
  have ht := d.terminals.toFinset
  have w := sharesTable d.graph d.edges hv hz
  have cost := value hv hh sh hz.fst w ht d.quota
  have rows := records hv hh sh hz.fst w d.terminals
  have ids := expand d.graph ht d.quota hz
  have success := (recover d.graph ht d.quota d.edges).isSome
  let answer := fun i (F : List (Fin (g i).2.1.length)) =>
    let z := finalState (g i)
    let y := Cert.build (H (g i)) z.1 (Move.shares (Wire.edges (g i)) (Wire.price (g i)) z)
    (F, y.valueQ (Wire.terminals (g i)).toFinset (Wire.quota (g i)),
      y.records (Wire.terminals (g i)))
  have body := ids.optionMap answer (fun u _ hid _ =>
    hid.pair ((cost.via u).pair (rows.via u)))
  apply (success.cond body Fast.none).congr
  intro i
  unfold Words.kPayload Wire.evaluate KSum.solve
  dsimp only
  split
  · rw [Option.map_map]
    rfl
  · rfl

theorem payload (s : Fast Γ (fun i => Wire.input.put (g i)))
    (sh : Small Γ (fun i => H (g i))) (offers : Menus Γ g) :
    Fast Γ (fun i => Words.kPayload (g i)) := by
  have d := Words.kFields s
  have hv := d.vertices.domain (fun _ x => List.mem_finRange x)
  have he := d.edges.domain (fun _ e => List.mem_finRange e)
  have st := loop (vs := fun i => Wire.vertices (g i)) d.graph d.edges hv he
    d.terminals d.quota (height d.epsNum d.epsDen) sh (fun _ e => List.mem_finRange e) offers
  exact finish d sh st

theorem machine (s : Fast Γ (fun i => Wire.input.put (g i)))
    (sh : Small Γ (fun i => H (g i))) (offers : Menus Γ g) :
    Fast Γ (fun i => Wire.machine (Wire.input.put (g i))) :=
  Words.kOutput (payload s sh offers)

end KSum.BT.MoveTime

namespace KSum.BT
open Precision

/-- Accounting parameter only. No procedure computing this number
is used or needed to stop the algorithm. -/
def scale (g : Wire.Instance) := allowance (MoveTime.H g) + (Wire.input.put g).length

theorem scale_input : Poly scale (fun g => (Wire.input.put g).length) :=
  Poly.base.mono fun _ => Nat.le_add_left _ _

theorem scale_fast :
    Fast (Words.inputScope Wire.input.put scale scale_input)
      (fun g => Wire.machine (Wire.input.put g)) := by
  let Γ := Words.inputScope Wire.input.put scale scale_input
  have s := Words.input_fast Wire.input.put scale scale_input
  have budget : Budget Γ MoveTime.H := Poly.base.mono fun _ => Nat.le_add_right _ _
  have d := Words.kFields (Γ := Γ) (g := fun g => g) s
  have dv := d.vertices.domain fun _ x => List.mem_finRange x
  have de := d.edges.domain fun _ e => List.mem_finRange e
  have hh := MoveTime.height d.epsNum d.epsDen
  refine MoveTime.machine (Γ := Γ) (g := fun g => g) s budget.height.levels ?_
  intro Δ u z hz
  exact (d.graph.via u).offers (dv.via u) (de.via u) (d.edges.via u)
    (d.vertices.via u) (d.terminals.via u) (hh.via u) (budget.via u) hz

/-- A single input exponent, with a double exponential in the height.
This is not a polynomial whose degree is allowed to vary with h. -/
def time (d h L : ℕ) := 2 ^ (2 ^ (8*h+d)) * (L+2)^d

theorem absorb (d h L : ℕ) : (allowance h + L + 2)^d ≤ time d h L := by
  have ha : 2 ≤ allowance h :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.one_le_pow (8*h) 2 (by decide))
  have hb : allowance h + L + 2 ≤ allowance h * (L+2) := by nlinarith
  refine (Nat.pow_le_pow_left hb d).trans ?_
  rw [mul_pow,time]
  apply Nat.mul_le_mul_right
  rw [allowance,← pow_mul,pow_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)

end KSum.BT
