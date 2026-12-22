import RP.SF167.RealCost
import RP.SF167.GraphTasks
import RP.SF167.StrandPosts
import RP.SF167.LightPaths
import RP.SF167.DeskStart
import RP.SF167.PortPicks

namespace R67.Few
open Finset Net.Band
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    [Fintype E] (g : Net V E D)
def route (u : V × V) :=
  Desk.rawList g univ (routeGrid g univ (baseCost g univ) u.1 u.2).trace

theorem route_ok (u : V × V) (hw : g.walk univ u.1 u.2) :
    g.walk (route g u) u.1 u.2 ∧ g.bill (route g u) ≤ g.amount u := by
  obtain ⟨hf,_,he⟩ := Desk.grid_spec base_nn hw
  obtain ⟨_,hx,hc⟩ := hf.cost
  refine ⟨hx,?_⟩
  rw [Net.amount,Net.metric,ite_eq_left hw,Parcel.direct]
  exact (hc.trans_eq he).trans_eq (by field_simp [p_pos.ne'])

def buy (W : Finset (V × V)) := W.biUnion (route g)

theorem supply (W : Finset (V × V)) (h : Parcel.Supplied g univ W) :
    Parcel.Supplied g (buy g W) W ∧ g.bill (buy g W) ≤ g.fare W := by
  constructor
  · intro e he
    exact g.lift_walk (route_ok g e (h e he)).1
      (fun _ hi => mem_biUnion.mpr ⟨_,he,hi⟩)
  exact (g.bill_family W (route g)).trans (sum_le_sum fun i hi => (route_ok g i (h i hi)).2)

omit [Fintype V] [Fintype E] in
theorem principal (T : Finset D) (Q : Finset E) (hh : g.Principal T Q) :
    g.coversEdges Q (g.important T) := by
  intro e he
  obtain ⟨d,hd,hp⟩ := hh.each _ he
  obtain ⟨hx,hy⟩ := g.important_ends hd
  exact ⟨_,(g.users_mem hx hy (hh.on _ hd)).mpr hp⟩

theorem represent (T : Finset D) (Q : Finset E) (hh : g.Principal T Q) :
    ∃ W : Finset (V × V), W.card ≤ 4*T.card ∧
      g.onNames T (buy g W) ∧ g.bill (buy g W) ≤ g.bill Q := by
  by_cases hn : Nonempty V
  case neg =>
    have ht : T=∅ := eq_empty_of_forall_notMem (fun d _ => hn ⟨(g.ask d).1⟩)
    subst T
    exact ⟨∅,by simp,fun _ he => (notMem_empty _ he).elim,by simpa [buy] using g.bill_nn Q⟩
  let X := g.important T
  have hc := principal g T Q hh
  obtain ⟨st⟩ := g.posts_exist hh.acyclic hc
  let f := fun W => (st.head W,st.tail W)
  let W := (g.labelsOf Q X).image f
  have hl : Parcel.Supplied g univ W := by
    intro e he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    exact g.lift_walk (st.ready _ hz) (subset_univ _)
  have he : g.licensed W T := by
    apply g.license
    intro l hd i hi
    obtain ⟨hx,hy⟩ := g.important_ends hi
    refine g.links_agree (B:=X) hh.acyclic ?_ _ hx _ hy (hh.on _ hi)
    intro z hz
    exact ⟨_,_,st.ready _ hz,st.line _ hz,hd _ (mem_image_of_mem f hz)⟩
  have ht : g.fare W ≤ g.bill Q := by
    have hc := g.cost_pairs (B:=g.labelsOf Q X) (f:=f)
      (z:=fun U => g.bill (g.strand Q X U)) (by
        intro U hU
        refine ⟨_,?_,le_rfl⟩
        rw [st.line _ hU]
        exact g.path_walk hh.acyclic (st.ready _ hU))
    exact hc.trans_eq (g.strand_sum Q X g.cost)
  have hs := supply g W hl
  have hb := g.strand_count hh.acyclic hc
  refine ⟨W,card_image_le.trans (hb.trans ?_),g.supply_forces he hs.1,hs.2.trans ht⟩
  have := g.important_bound T
  omega

theorem exact (T : Finset D) (Q : Finset E) (hh : g.onNames T Q) {n : ℕ} (hn : T.card ≤ n) :
    ∃ W ∈ Parcel.picks (univ : Finset (V × V)) (4*n),
      g.onNames T (buy g W) ∧ g.bill (buy g W) ≤ g.bill Q := by
  obtain ⟨K,hK,hk⟩ := g.principal_exists hh
  obtain ⟨W,hW,hw,hp⟩ := represent g T K hk
  exact ⟨W,Parcel.in_picks.mpr ⟨subset_univ _,hW.trans (Nat.mul_le_mul_left 4 hn)⟩,
    hw,hp.trans (g.bill_mono hK)⟩
end
end R67.Few
