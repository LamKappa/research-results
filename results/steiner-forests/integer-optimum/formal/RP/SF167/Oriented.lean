import RP.SF167.PathMask
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}


def branch (F : Finset E) (a : V) (i : E) :=
  i ∈ F ∧ g.walk F (g.ends i).1 a

def tip (F : Finset E) (a : V) (i : E) :=
  if (g.ends i).1 ∈ g.face F a i then (g.ends i).1 else (g.ends i).2
def heel (F : Finset E) (a : V) (i : E) :=
  if (g.ends i).1 ∈ g.face F a i then (g.ends i).2 else (g.ends i).1

omit [Fintype V] [DecidableEq V] in
theorem path_origin (hw : g.walk F x y) (hi : i ∈ g.path F x y) : g.branch F x i := by
  obtain ⟨h1,h2⟩ := g.in_path.mp hi
  by_contra hn
  have h3 : ¬ g.walk F (g.ends i).1 x := fun h => hn ⟨h1,h⟩
  have h4 : ¬ g.walk F (g.ends i).2 x := mt ((g.block_restrict (g.walk_edge h1) x).mpr) h3
  let l : V → Bit := fun v => if g.walk (F.erase i) v x then 1 else 0
  have hc : g.closed F l := by
    intro j hj
    by_cases he : j=i
    · subst j
      simp [l,mt (fun h => g.lift_walk h (erase_subset i F)) h3,
        mt (fun h => g.lift_walk h (erase_subset i F)) h4]
    · simp only [l,g.block_restrict (g.walk_edge (mem_erase.mpr ⟨he,hj⟩)) x]
  have he := g.walk_const hw hc
  have hy : ¬g.walk (F.erase i) y x := mt (fun h => g.walk_symm h) h2
  simp [l,g.walk_self,hy] at he

theorem face_path (hw : g.walk F x a) :
    x ∈ g.face F a i ↔ i ∈ g.path F a x := by
  rw [in_face,g.path_symm F a x,in_path]
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨?_,h2⟩
    by_contra hn
    exact h2 (by rwa [erase_eq_of_notMem hn])
  exact fun h => ⟨hw,h.2⟩

theorem tip_edge (F : Finset E) (a : V) (i : E) :
    (g.heel F a i = (g.ends i).1 ∧ g.tip F a i = (g.ends i).2) ∨
    (g.heel F a i = (g.ends i).2 ∧ g.tip F a i = (g.ends i).1) := by
  unfold heel tip
  split <;> simp

theorem heel_connected (h : g.branch F a i) :
    g.walk F (g.heel F a i) a ∧ g.walk F (g.tip F a i) a := by
  have h2 := h.2
  have h1 := (g.block_restrict (g.walk_edge h.1) a).mp h.2
  rcases g.tip_edge F a i with ⟨he,ht⟩|⟨he,ht⟩ <;> rw [he,ht] <;> exact ⟨by assumption,by assumption⟩

theorem entrance (hf : g.forest F) (h : g.branch F a i) :
    g.heel F a i ∉ g.face F a i ∧ g.tip F a i ∈ g.face F a i := by
  have hne : ¬ ((g.ends i).1 ∈ g.face F a i ↔ (g.ends i).2 ∈ g.face F a i) :=
    fun he => g.face_jump hf h.1 h.2 (sub_eq_zero.mpr (tagged.mpr he))
  unfold heel tip
  split
  next ht => exact ⟨fun hh => hne (iff_of_true ht hh),ht⟩
  next ht => exact ⟨ht,by by_contra hh; exact hne (iff_of_false ht hh)⟩

theorem heel_tip_agree (hi : i ∈ F) (hn : i ≠ j) :
    g.heel F a i ∈ g.face F a j ↔ g.tip F a i ∈ g.face F a j := by
  have h0 := tagged.mp (g.face_closed F a j _ (mem_erase.mpr ⟨hn,hi⟩))
  rcases g.tip_edge F a i with ⟨he,ht⟩|⟨he,ht⟩ <;> rw [he,ht]
  · exact h0
  · exact h0.symm

theorem face_unique (hf : g.forest F) (hi : g.branch F a i) (he : g.face F a i=g.face F a j) :
    i=j := by
  by_contra hn
  have hh := g.heel_tip_agree (a:=a) hi.1 hn
  rw [← he] at hh
  obtain ⟨h1,h2⟩ := g.entrance hf hi
  exact h1 (hh.mpr h2)

theorem tip_desc (hf : g.forest F) (hi : g.branch F a i) (hj : j ∈ F) :
    g.tip F a i ∈ g.face F a j ↔ g.face F a i ⊆ g.face F a j := by
  obtain ⟨h1,h2⟩ := g.entrance hf hi
  refine ⟨fun h => ?_,fun h => h h2⟩
  rcases g.face_nested F a i hi.1 j hj with hs|hs|hs
  · exact hs
  · by_cases hn : i=j
    · rw [hn]
    · exact False.elim (h1 (hs ((g.heel_tip_agree hi.1 hn).mpr h)))
  · exact False.elim (disjoint_left.mp hs h2 h)

theorem heel_desc (hf : g.forest F) (hi : g.branch F a i) (hj : j ∈ F) :
    g.heel F a i ∈ g.face F a j ↔ g.face F a i ⊂ g.face F a j := by
  by_cases hn : i=j
  · subst j
    simp [(g.entrance hf hi).1]
  · rw [g.heel_tip_agree hi.1 hn,g.tip_desc hf hi hj]
    exact ⟨fun h => ⟨h,fun k => hn (g.face_unique hf hi (Subset.antisymm h k))⟩,fun h => h.1⟩

end
end R67.Net
