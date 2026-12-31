import RP.SF165.Stop.LeafCost
import RP.SF165.Stop.Degrees
import RP.SF165.Stop.LeafUnit

/-! At a last leaf cut, the marked winner is really maximal on its
side for the original prizes, regardless of increases of analytical
port values. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split R67.Net
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B X Y : Finset V} {x y z r v : V} {e i j : I}
    {p q d : V → ℚ} {w c : I → ℚ} {b t u : ℚ}

namespace Scan
variable {a : Scan V I} {n m : ℕ}

variable {f : Preference V}

def Holds (a : Scan V I) (f : Preference V) (T : Finset I) (x : V) :=
  ∀ v ∈ a.names, Same a.side T v x → f.key v ≤ f.key x

omit [DecidableEq V] [DecidableEq I] in
theorem Holds.more (h : a.Holds f R x) (hr : R ⊆ T) : a.Holds f T x :=
  fun _ hv hm => h _ hv (hm.sub hr)

theorem leaf_wins (h : a.Sound) (hf : f.ordered a.p a.names)
    (hr : f.best a.names a.root) (hx : x ≠ a.root) (hl : a.leaf f x n) :
    ∃ T ⊆ a.edges, a.Holds f T x ∧
      a.mesh.time (n+1) - a.p x ≤ gain a.side a.names a.p a.w T := by
  have hax : x ∈ a.active n := f.sub _ _ _ hl.1
  have hxr := lead h hax
  have hx' := true_shown h n hax
  have hr' := true_shown h n hxr
  have hn : ¬Same a.side (a.cuts n) x a.root := fun he =>
    hx (f.apart _ _ _ _ hl.1 _ (hr.wins _ _ (live_sub _ _) hxr) he)
  have ho := (front h hr hxr).root
  obtain ⟨i,hi,hxi,hh⟩ :=
    leaf_split (h.nested.sub (live_sub _ _)) hr' hx' ho hn hl.2
  have hne : ¬(x ∈ a.side i ↔ a.root ∈ a.side i) := fun he => ho _ hi (he.mp hxi)
  obtain ⟨T,hT,hc⟩ := channel_at h hi hx' hr' hne
  have hxA := (live_iff.mp hax).1
  have hh' : a.Holds f T x := by
    intro v hv he
    by_cases hv' : a.mesh.time n < a.p v
    · have hv₀ : v ∈ a.active n := live_iff.mpr ⟨hv,hv'⟩
      have hvi := (he i (hT.sub (mem_singleton_self _))).mpr hxi
      exact (mem_filter.mp hl.1).2 v hv₀ (hh v (true_shown h n hv₀) hvi).symm
    exact le_of_not_gt fun ht => hv' ((live_iff.mp hax).2.trans_le
      (hf x hxA v hv ht.le))
  exact ⟨T,hT.legal,hh',hc.saving (fun _ hv => (h.prize _ hv).2.1)
    (h.prize _ hxA).1 (fun _ hv he => hf _ hv x hxA (hh' _ hv he))⟩

theorem harvest_one (h : a.Sound) (hf : f.ordered a.p a.names)
    (hr : f.best a.names a.root) (hx : x ≠ a.root) (hl : 0 < a.lastLeaf f x) :
    ∃ T ⊆ a.edges, a.Holds f T x ∧
      a.lastLeaf f x - a.p x ≤ gain a.side a.names a.p a.w T := by
  obtain ⟨n,_,hn,he⟩ := Mesh.last_at hl
  rw [lastLeaf,he]
  exact leaf_wins h hf hr hx hn

end Scan

end
end R65.Stop.Cut
