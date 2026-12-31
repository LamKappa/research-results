import RP.SF165.Stop.Local
import RP.SF165.Stop.Request

/-! The largest prize is absent from the marked list in this branch.
The actual second point may receive its entire prize. Its presence
cannot displace another marked local winner. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N H F R T Z : Finset E} {A S B M X Y U : Finset V}
    {x y v r : V} {p q d : V → ℚ} {w : E → ℚ} {a b t : ℚ}

namespace Body
open Cut Cut.Scan
variable {c : Scan V E} {f : Preference V} {n : ℕ}

def bumped (c : Scan V E) (f : Preference V) (j x : V) :=
  if x=j then c.p j else c.credit f x

omit [Fintype V] in
theorem bumped_bounds (h : c.Sound) (f : Preference V) (j : V)
    (hx : x ∈ c.names) : 0 ≤ bumped c f j x ∧ bumped c f j x ≤ c.p x := by
  unfold bumped
  split
  next he => subst x; exact ⟨(h.prize _ hx).1,le_rfl⟩
  exact credit_bounds h f hx

omit [Fintype V] in
theorem bumped_fits (h : c.Sound) (f : Preference V) (j : V) (hx : x ∈ c.names) :
    c.mesh.fits (bumped c f j x) := by
  unfold bumped
  split
  next he => subst x;exact h.base_grid _ hx
  exact Mesh.last_exact ..

omit [Fintype V] in
theorem bumped_live (h : c.Sound) (hf : f.ordered c.p c.names) {j : V}
    (hx : x ∈ c.names) (hd : c.mesh.time n < bumped c f j x) :
    x ∈ c.active n ∧ (x=j ∨ x ∈ c.occupied f n) := by
  refine ⟨live_iff.mpr ⟨hx,hd.trans_le (bumped_bounds h f j hx).2⟩,?_⟩
  rcases eq_or_ne x j with he|he
  · exact .inl he
  rw [bumped,ite_eq_right he] at hd
  exact .inr (credit_at hf hd)

omit [Fintype V] in
theorem bump_unique {j : V} (hj : f.best (c.names.erase c.root) j)
    (hx : x ∈ c.occupied f n) (hr : x ≠ c.root) (hj' : j ∈ c.active n)
    (he : Same c.side (c.cuts n) x j) : x = j := by
  have hu := (live_iff.mp (f.sub _ _ _ hx)).1
  exact f.injective (le_antisymm (hj.2 x (mem_erase.mpr ⟨hr,hu⟩))
    ((mem_filter.mp hx).2 _ hj' he))

theorem grant_channel (h : Actual g N p c) (hf : f.ordered c.p c.names)
    {j : V} (hj : f.best (c.names.erase c.root) j)
    (hx : x ∈ c.names.erase c.root) (hy : y ∈ c.names.erase c.root) (hne : x ≠ y)
    (hpos : 0 < bumped c f j x) (hle : bumped c f j x ≤ bumped c f j y)
    (hw : ∀ v ∈ A, v ∈ c.names ∧ bumped c f j x ≤ c.q v) :
    ∃ T, NetCost.Channel (changed g c.w) c.edges c.support A p x y (bumped c f j x) T := by
  obtain ⟨n,he⟩ := Mesh.exact_time (bumped_fits h.sound f j (mem_erase.mp hx).2).1 hpos.le
  cases n with
  | zero => rw [he,Mesh.start] at hpos;exact (lt_irrefl _ hpos).elim
  | succ n =>
    have hi : c.mesh.time n < bumped c f j x := (c.mesh.rising (Nat.lt_succ_self _)).trans_eq he.symm
    obtain ⟨ha,hx'⟩ := bumped_live h.sound hf (mem_erase.mp hx).2 hi
    obtain ⟨hb,hy'⟩ := bumped_live h.sound hf (mem_erase.mp hy).2 (hi.trans_le hle)
    rw [he]
    refine h.at_level ha hb (fun _ hv => ⟨(hw _ hv).1,he.ge.trans (hw _ hv).2⟩) ?_
    intro hh
    rcases hx' with rfl|hx' <;> rcases hy' with rfl|hy'
    · exact hne rfl
    · exact hne (bump_unique hj hy' (mem_erase.mp hy).1 ha hh.symm).symm
    · exact hne (bump_unique hj hx' (mem_erase.mp hx).1 hb hh)
    exact hne (f.apart _ _ _ _ hx' _ hy' hh)

theorem permit (h : Actual g N p c) (hf : f.ordered c.p c.names) {j : V}
    (hj : f.best (c.names.erase c.root) j) (hm : M ⊆ c.support.erase c.root)
    (hw : ∀ v ∈ A, v ∈ c.names ∧ c.p j ≤ c.q v) :
    NetCost.Request (changed g c.w) c.edges c.support M A p (bumped c f j) := by
  refine ⟨h.forest,hm.trans (erase_subset _ _),?_⟩
  have ht (v) (hv : v ∈ M) : v ∈ c.names.erase c.root :=
    mem_erase.mpr ⟨(mem_erase.mp (hm hv)).1,(mem_filter.mp (mem_erase.mp (hm hv)).2).1⟩
  intro x hx y hy hne hpos hle _
  apply grant_channel h hf hj (ht x hx) (ht y hy) hne hpos hle
  intro u hu
  rcases mem_union.mp hu with hw'|h'
  · have hp := hf _ (mem_erase.mp (ht _ hx)).2 _ (mem_erase.mp hj.1).2 (hj.2 _ (ht _ hx))
    exact ⟨(hw _ hw').1,(bumped_bounds h.sound f j (mem_erase.mp (ht _ hx)).2).2.trans
      (hp.trans (hw _ hw').2)⟩
  obtain ⟨hum,hd⟩ := mem_filter.mp h'
  have hn := (mem_erase.mp (ht _ hum)).2
  exact ⟨hn,hd.trans ((bumped_bounds h.sound f j hn).2.trans (h.sound.prize _ hn).2.1)⟩

end Body

end
end R65.Stop
