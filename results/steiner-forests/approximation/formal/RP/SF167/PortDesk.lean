import RP.SF167.PortBand
import RP.SF167.PortFleet
import RP.SF167.BandStart
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical

variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H : Finset V}
    {L S T B A : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u : I → ℚ} {k h c s t b : ℚ}
variable {P Q R : Prefix g a H} {J K : Finset I} {m n : ℕ}
variable {X Y W : Finset V}
variable [Fintype E] {q : V → V → ℚ}
open Net.Band


/-- Only real physical paths are available in the attachment problem. -/
def direct (g : Net V E D) (x y : V) : ℚ :=
  p * routeCost g univ (baseCost g univ) x y

omit [DecidableEq I] in
theorem direct_link (hw : g.walk univ x y) : Link g x y (direct g x y) := by
  have hr := trip_base ((route_spec base_nn).real _ _ hw)
  obtain ⟨F,_,hc,he⟩ := hr
  exact ⟨F,he _ (mem_singleton_self _),mul_le_mul_of_nonneg_left hc p_pos.le⟩

theorem direct_le (hw : Link g x y c) : direct g x y ≤ c := by
  obtain ⟨F,hf,hc⟩ := hw
  obtain ⟨a,ha,h⟩ := Net.to_root (g:=g) (x:=x) (S:={y}) (subset_univ F)
    (fun _ hv => by rw [mem_singleton.mp hv]; exact hf)
  obtain ⟨w,hw,hq⟩ := base_code h (mem_singleton_self _)
  exact (mul_le_mul_of_nonneg_left ((shortest (route_spec base_nn) hq).trans
    (hw.trans ha)) p_pos.le).trans hc

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem Link.nn (hc : Link g x y c) : 0 ≤ c := by
  obtain ⟨F,_,he⟩ := hc
  exact (mul_nonneg p_pos.le (g.bill_nn F)).trans he

structure Desk (g : Net V E D) (a : I → Pouch D) (u : I → ℚ) (L : Finset I) (h : ℚ)
    (q : V → V → ℚ) : Prop where
  fee : 0 ≤ h
  nonneg : ∀ x y, g.walk univ x y → 0 ≤ q x y
  ship : ∀ H x y, g.walk univ x y → Deliver g a H u L x y (q x y) h

theorem ground (g : Net V E D) (a : I → Pouch D) (u : I → ℚ) :
    Desk g a u ∅ 0 (direct g) := by
  refine ⟨le_rfl,fun x y hw => (direct_link hw).nn,?_⟩
  intro H x y hw P _
  obtain ⟨Q,ha,hb⟩ := (direct_link hw).use P u (g.walk_self _ x)
  exact ⟨Q,ha,by simpa using hb⟩

def jointPrice (g : Net V E D) (q : V → V → ℚ) (h : ℚ) (x y : V) :=
  min (direct g x y) (q x y + h)

theorem Desk.build (hd : Desk g a u L h q) (hw : g.walk univ x y) :
    Panel g a L u h x {x,y} (jointPrice g q h x y) := by
  unfold jointPrice
  rcases le_total (direct g x y) (q x y+h) with h1|h1
  · rw [min_eq_left h1]
    obtain ⟨F,hf,hc⟩ := direct_link hw
    have ht : ∀ v ∈ ({x,y} : Finset V), g.walk F x v := by
      intro v hv
      rcases mem_insert.mp hv with h|h
      · rw [h]; exact g.walk_self _ _
      · rw [mem_singleton.mp h]; exact hf
    exact (Panel.tree g a L u hd.fee ht).relax (Subset.refl _) hc
  · rw [min_eq_right h1]
    exact panel_leg (fun H => hd.ship _ _ _ hw)

theorem Desk.joint_nn (hd : Desk g a u L h q) (hw : g.walk univ x y) :
    0 ≤ jointPrice g q h x y :=
  le_min (direct_link hw).nn (add_nonneg (hd.nonneg _ _ hw) hd.fee)

theorem Desk.run (hd : Desk g a u L h q) (he : Mesh g univ (jointPrice g q h) X Y n c)
    (hp : Panel g a L u h x X s) : Panel g a L u h x Y (s+c) := by
  induction he generalizing s with
  | stop => rw [add_zero]; exact hp
  | @arc X R v w n c hx hw _ ih =>
    have hh := (hp.plus (hd.build hw) hx).relax
      (show insert w X ⊆ X ∪ {v,w} by intro z hz; simp at hz ⊢; tauto) le_rfl
    rw [← add_assoc]
    exact ih hh

theorem Desk.wire (hd : Desk g a u L h q) (he : Wire g univ (jointPrice g q h) x Y n c) :
    Panel g a L u h x Y c := by
  obtain ⟨R,hr,m,_,z,hz,h⟩ := he
  exact (hd.run h (Panel.zero _ _ _ _ _ _)).relax hr (by simpa using hz)

end
end R67.Parcel
