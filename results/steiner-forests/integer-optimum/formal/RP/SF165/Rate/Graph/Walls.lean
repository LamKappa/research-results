import RP.SF165.Rate.Graph.Chain
namespace R65.Rate.Graph
open R67 Finset
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V] [DecidableEq E] [Fintype E]
  {G : Ends V E} {v : E → M} {h e u : E} {S T : Finset V}

def Buddy (v : E → M) (h e : E) := ∃ f, v e + v f = v h

def wall (G : Ends V E) (h : E) (S : Finset V) := (G.cut S).erase h
@[simp] theorem mem_wall : e ∈ wall G h S ↔ e ≠ h ∧ e ∈ G.cut S := mem_erase

theorem Shore.pair_card (hs : Shore G h S) : (wall G h S).card = 2 := by
  rw [wall,card_erase_of_mem hs.through,hs.size]

theorem Code.wall_sum (c : Code G v) (hs : Shore G h S) :
    ∑ i ∈ wall G h S, v i = v h := by
  have hz := c.zero S
  rw [← sum_erase_add _ _ hs.through] at hz
  exact opposite.mp hz

theorem Code.wall_partner (c : Code G v) (hs : Shore G h S) (he : e ∈ wall G h S) :
    ∃ f, e ≠ f ∧ wall G h S = {e,f} ∧ v e + v f = v h := by
  obtain ⟨i,j,hn,hp⟩ := card_eq_two.mp hs.pair_card
  have hh := c.wall_sum hs
  rw [hp,sum_pair hn] at hh
  rw [hp,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl
  · exact ⟨j,hn,hp,hh⟩
  exact ⟨i,Ne.symm hn,hp.trans (pair_comm ..),(add_comm ..).trans hh⟩

omit [DecidableEq E] in
theorem Code.buddy_sep (c : Code G v) (hb : v e+v u = v h) :
    e ≠ h ∧ u ≠ h ∧ e ≠ u := by
  refine ⟨?_,?_,?_⟩
  · intro a; subst e
    exact c.nonzero u (add_left_cancel (hb.trans (add_zero _).symm))
  · intro a; subst u
    exact c.nonzero e (add_right_cancel (hb.trans (zero_add _).symm))
  intro a; subst u
  exact c.nonzero h (hb.symm.trans (bits_add _))

theorem Code.buddy_shore (c : Code G v) (hb : v e+v u = v h) :
    ∃ S, Shore G h S ∧ wall G h S = {e,u} := by
  obtain ⟨a,b,d⟩ := c.buddy_sep hb
  have he : h ∉ ({e,u} : Finset E) := by simp [Ne.symm a,Ne.symm b]
  have hz : ∑ i ∈ insert h ({e,u} : Finset E), v i = 0 := by
    rw [sum_insert he,sum_pair d,hb,bits_add]
  obtain ⟨U,hU,hc⟩ := c.cuts hz
  have hh : h ∈ G.cut U := hc.symm ▸ mem_insert_self ..
  have hr : ¬(G.a h ∈ U ↔ G.b h ∈ U) := G.mem_cut.mp hh
  have hcut (S : Finset V) (hm : S ⊆ G.verts) (hs : G.a h ∈ S) (ht : G.b h ∉ S)
      (hw : G.cut S = insert h ({e,u} : Finset E)) :
      Shore G h S ∧ wall G h S = {e,u} := by
    refine ⟨⟨hm,hs,ht,?_⟩,?_⟩
    · rw [hw,card_insert_of_notMem he,card_pair d]
    rw [wall,hw,erase_insert he]
  by_cases hu : G.a h ∈ U
  · exact ⟨U,hcut U hU hu (by tauto) hc⟩
  exact ⟨G.verts \ U,hcut _ sdiff_subset (mem_sdiff.mpr ⟨G.a_mem _,hu⟩)
    (by simp;tauto) ((G.cut_flip U).trans hc)⟩

theorem Code.same_wall (c : Code G v) (hs : Shore G h S) (ht : Shore G h T)
    (he : e ∈ wall G h S) (hf : e ∈ wall G h T) : S = T := by
  obtain ⟨i,_,u,hi⟩ := c.wall_partner hs he
  obtain ⟨j,_,w,hj⟩ := c.wall_partner ht hf
  have eq : i=j := c.unique (add_left_cancel (hi.trans hj.symm))
  subst j
  apply c.shore_eq hs ht
  exact (insert_erase hs.through).symm.trans
    ((congrArg (insert h) (u.trans w.symm)).trans (insert_erase ht.through))

theorem Code.wall_iff (c : Code G v) :
    Buddy v h e ↔ ∃ S, Shore G h S ∧ e ∈ wall G h S := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨S,hS,he⟩ := c.buddy_shore hu
    exact ⟨S,hS,he.symm ▸ mem_insert_self ..⟩
  rintro ⟨S,hs,he⟩
  obtain ⟨u,_,_,hu⟩ := c.wall_partner hs he
  exact ⟨u,hu⟩

end
end R65.Rate.Graph
