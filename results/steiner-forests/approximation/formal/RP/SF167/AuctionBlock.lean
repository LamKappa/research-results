import RP.SF167.LocalPivot
namespace R67
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}
variable [tune : Precision]

structure Scene (g : Net V E D) (P F : Finset E) (h : History E) (Y : ℚ) (T : Finset (Era V E)) where
  clock : ActualClock g P F h Y T
  history : g.Progress P g.cost h
  minimal : g.Minimal P F
  paths : E → Mask D
  routing : g.Routing P F paths
  cap : Finset V → ℕ
  low : ∀ J,baseRank ≤ cap J
  high : ∀ J,cap J ≤ threshold rounds
  small : endBill g P F T cap ≤ tiny*g.bill F
  pivot : Finset V → Finset D
  basis : ∀ J,Pivot g P F T cap J (pivot J)
  scale : ℚ
  floor : Floor T scale
  shift : Shift
  missed : totalGap g P F T scale shift ≤ 3*tiny*g.bill F

theorem make (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)
    (hf : g.Minimal P F) {p : E → Mask D} (hr : g.Routing P F p) (hy : Y ≤ g.bill F) :
    ∃ a : Scene g P F h Y T,a.paths=p := by
  obtain ⟨m,hm,hb⟩ := choose_cutoffs hc hf hh
  obtain ⟨s,hs⟩ := floor_exists hc
  obtain ⟨l,hl⟩ := good_shift hc hf hh hy s
  choose d hd using (fun J => choose_pivot hc J m)
  rw [one_mul] at hb
  exact ⟨⟨hc,hh,hf,p,hr,m,fun J => (hm J).1,fun J => (hm J).2,hb,d,hd,s,hs,l,hl⟩,rfl⟩

namespace Scene
variable (a : Scene g P F h Y T)

def known (i : Mask D) := covers g P F T a.cap i
def basic (i : Mask D) := a.known i ∧ (owners g P F i).card=1
def early (i : Mask D) (J : Finset V) := owners g P F i={J} ∧ ¬a.basic i
def pureWords (J : Finset V) := (g.labels P h).filter fun i => a.basic i ∧ owners g P F i={J}
def usualGroup (r : Era V E) (C : Finset V) := validZone g P F T a.scale a.shift r C
def normal (r : Era V E) (U : Finset V) := a.usualGroup r (holder g r U)
def group (J : Finset V) := zone g P F T a.scale a.shift J

def failure (i : Mask D) := ∃ j ∈ Parcel.rights g P h i, ¬a.known j
def reliable (i : Mask D) := a.known i ∧ ¬a.failure i
def display (Q : Finset (Finset V)) :=
  (g.labels P h).filter fun i => a.reliable i ∧ owners g P F i ⊆ Q

theorem pivot_high (J : Finset V) : (a.pivot J).card ≤ threshold rounds :=
  (a.basis J).length.trans (a.high J)

theorem pivots (hk : a.known i) (hj : J ∈ owners g P F i) :
    ∃ d ∈ a.pivot J,i d ≠ 0 := (a.basis J).witness hj (hk J hj)

theorem extend_known (hk : a.reliable i) (hj : j ∈ Parcel.rights g P h i) : a.known j :=
  Classical.byContradiction fun h => hk.2 ⟨j,hj,h⟩

omit tune in
theorem ownership_sub (hj : j ∈ Parcel.rights g P h i) :
    owners g P F j ⊆ owners g P F i := by
  intro J hJ
  obtain ⟨d,hd,h⟩ := owner_iff.mp hJ
  exact owner_iff.mpr ⟨d,Badge.wanted_sub hj d hd,h⟩

theorem early_at (hr : r ∈ T) (hu : U ∈ g.active r.old) (he : a.early (word g U) J) :
    a.cap J < count g P F r J := by
  apply lt_of_not_ge
  intro h
  apply he.2
  refine ⟨?_,by rw [he.1,card_singleton]⟩
  intro K hK
  have hn := mem_singleton.mp (he.1 ▸ hK : K ∈ ({J} : Finset (Finset V)))
  exact ⟨r,hr,U,hu,rfl,hn.symm ▸ h⟩

theorem usual (hr : r ∈ T) (hu : U ∈ g.active r.old) (hn : a.normal r U)
    (hj : J ∈ owners g P F (word g U)) :
    a.known (word g U) ∧ owners g P F (word g U) ⊆ a.group J := by
  have hsub : U ∈ localRows g r (holder g r U) := mem_filter.mpr ⟨hu,rfl⟩
  refine ⟨fun K hK => ?_,?_⟩
  · have hp := regular a.clock hr hsub a.floor hn hK hj
    exact ⟨r,hr,U,hu,rfl,hp.2.trans (a.low _)⟩
  intro K hK
  have hp := regular a.clock hr hsub a.floor hn hj hK
  rw [group,hp.1]
  exact zone_self ..

end Scene
end Season
end Era
end
end R67
