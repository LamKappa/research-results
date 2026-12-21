import Word3.RankBinHeader

namespace Word3.Rank.BinData.Layout
open Word3.Ram DotRam Packed Partition
variable {A : Type} [DecidableEq A] {p d k s w c : ℕ} [hp : Fact p.Prime]
variable {L : Layout A p d} {m : Store}

def fixed (L : Layout A p d) (k j : ℕ) :=
  L.Safe k j ∨ j = 46 ∨ j = 47

omit [DecidableEq A] hp in
theorem fixed_frame {j : ℕ} (hj : L.fixed k j) (fit : L.Fits k s w) :
    (j < 54 ∨ 60 ≤ j) ∧ (j < L.typesAt ∨ L.typesAt+L.count ≤ j) ∧
    5 ≤ j ∧ j ≠ 14 ∧ (j < 14 ∨ (22 ≤ j ∧ (j < 37 ∨ 45 ≤ j))) ∧
    (j < L.table ∨ L.stop k ≤ j) := by
  have := fit.start
  unfold fixed Safe at hj
  have ht : L.typesAt+L.count ≤ L.stop k := by unfold stop endAt outBase table;omega
  unfold table
  omega

theorem evaluate_run (I : Store) (r : ℕ) (h : L.Ready m) (fit : L.Fits k s w)
    (z : Frame d k) (hz : Coordinates m 60 (coord z)) (hc : m 41 = c)
    (hlim : c + limit p k L.count ≤ w) :
    ∃ out t, Run I r s w (evaluate p k) m out t ∧ t ≤ cost p k L.count ∧
      out 41 = ↑(c + L.term z) ∧ ∀ j, L.fixed k j → out j = m j := by
  have ht := fit.start
  have hu := fit.right
  have hq : p^k ≤ w := by have := fit.width;unfold width at this;omega
  obtain ⟨v,rv,reg,hv⟩ := fetch_run I r h fit
  have fv : L.Steady k m v := fun j hj => hv j (fixed_frame (Or.inl hj) fit).1
  have ready := h.move fit fv
  have cz : Coordinates v 60 (coord z) := fun i =>
    (hv _ (by omega)).trans (hz i)
  obtain ⟨u,ru,types,fu⟩ := type_loop I r fit.word fit.dim L.x (coord z) fit.pos fit.posEnd
    fit.right fit.digits ready.posData fit.digEnd ready.values cz hq reg
  have same (j) (hj : L.fixed k j) : u j = m j := by
    obtain ⟨h₀,h₁,_⟩ := fixed_frame hj fit
    exact (fu _ h₀ h₁).trans (hv _ h₀)
  have ready' := h.move fit (show L.Steady k m u from fun j hj => same _ (Or.inl hj))
  obtain ⟨q,rq,init,g⟩ := point_run I r ready' fit
  have same' (j) (hj : L.fixed k j) : q j = m j := by
    obtain ⟨_,_,h₀,h₁,_⟩ := fixed_frame hj fit
    exact (g j h₀ h₁).trans (same _ hj)
  have src := (h.move fit (show L.Steady k m q from fun j hj => same' _ (Or.inl hj))).tagData
  have dest : data q L.typesAt L.side.items (fun i => pack (project z (L.x i))) :=
    data_move types fun j hj _ => g j (by omega) (by omega)
  have h41 : q 41 = c := (g _ (by decide) (by decide)).trans
    ((fu _ (by decide) (Or.inl (by omega))).trans ((hv _ (by decide)).trans hc))
  have htable : 45 ≤ L.table := by unfold table;omega
  obtain ⟨out,t,rr,hcost,he,hframe⟩ :=
    BinData.one I r fit.word fit.width (by have := fit.tags;omega : 22 ≤ L.side.loc.tags)
      (show 22 ≤ L.typesAt by omega) (fit.tagsEnd.trans (Nat.le_add_right _ _))
      le_rfl htable fit.space fit.square L.side.unique fit.ids z src dest init
      ((g _ (by decide) (by decide)).trans ready'.hist)
      ((g _ (by decide) (by decide)).trans ready'.n) h41 fit.bound fit.nth hlim
  have run := Run.seq rv (Run.seq ru (Run.seq rq rr))
  refine ⟨_,_,run,?_,he,?_⟩
  · unfold cost count at *
    omega
  intro j hj
  obtain ⟨_,_,h₀,_,h₁,h₂⟩ := fixed_frame hj fit
  refine Eq.trans ?_ (same' _ hj)
  rcases h₁ with hl|⟨hl,hr⟩
  · exact hframe.1 _ h₀ hl
  · exact hframe.2 _ hl hr h₂

end Word3.Rank.BinData.Layout
