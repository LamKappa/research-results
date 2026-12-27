import Candidate.Offline2087.TurnProof
import Candidate.Offline2087.Field
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota Island

variable {V C : Type}
def mapEdge (ρ : V → V) (e : Edge V) := (ρ e.1,ρ e.2)
def mapGraph (ρ : V → V) (g : Graph V) := g.map (mapEdge ρ)
def mapRide (ρ : V → V) (g : Paint C V) : Paint C V :=
  fun i => mapGraph ρ (g i)
def pullMetric (d : Space V) (ρ : V → V) (w : Rat) (n : 0≤w) : Space V where
  d x y := d.d (ρ x) (ρ y)*w
  pos _ _ := Rat.mul_nonneg (d.pos ..) n
  symm _ _ := congrArg (· * w) (d.symm ..)
  diag _ := by rw [d.diag,Rat.zero_mul]
  tri x y z := by
    rw [←Rat.add_mul]
    exact Rat.mul_le_mul_of_nonneg_right (d.tri _ _ _) n

variable {d : Space V} {ρ : V → V} {w : Rat} {g : Graph V} {x : V}
theorem projected_hit (ρ : V → V) (k : x∈vertices g) :
    ρ x∈vertices (mapGraph ρ g) := by
  obtain ⟨e,m,t⟩ := (vertex_iff ..).mp k
  apply (vertex_iff ..).mpr
  refine ⟨mapEdge ρ e,List.mem_map.mpr ⟨_,m,rfl⟩,?_⟩
  rcases t with rfl|rfl
  · exact .inl rfl
  · exact .inr rfl

theorem supported {p q : List V} (h : attached p g) (a : ∀ x∈p, ρ x∈q) :
    attached q (mapGraph ρ g) := by
  intro S r c e m
  obtain ⟨i,u,rfl⟩ := List.mem_map.mp m
  exact h (S ∘ ρ) (fun x j => r _ (a _ j))
    (fun e k => c (mapEdge ρ e) (List.mem_map.mpr ⟨_,k,rfl⟩)) i u

theorem cost_map (d : Space V) (ρ : V → V) (g : Graph V) (n : 0≤w) :
    sumOn g (fare (pullMetric d ρ w n))=sumOn (mapGraph ρ g) (fare d)*w := by
  rw [mapGraph,sum_map,←sum_scale];rfl

theorem identity_edges {xs : List V} (k : ∀ x∈xs, ρ x=x) (h : Local xs g) :
    mapGraph ρ g=g := by
  change g.map _=g
  apply Eq.trans _ (List.map_id (l:=g))
  apply List.map_congr_left
  intro e m
  rw [mapEdge,k _ (h e m).1,k _ (h e m).2];rfl

theorem map_flips (ρ : V → V) (S : V → Bool) (g : Graph V) :
    flips S (mapGraph ρ g)=flips (S ∘ ρ) g := by rw [flips,mapGraph,Join.toggle_map];rfl

theorem map_even [DecidableEq V] {vs : List V} (all : ∀ x, x∈vs)
    (nd : vs.Nodup) (ρ : V → V) (v : Network.even g) : Network.even (mapGraph ρ g) := by
  have a : ∀ x, odd x g=odd x [] := fun x => v x
  intro x
  rw [←odd_at,map_flips,flip_together all nd a]
  rfl

theorem map_packed [DecidableEq V] {vs : List V} (all : ∀ x, x∈vs)
    (nd : vs.Nodup) {p q : List V} (a : ∀ x∈p, ρ x∈q) (h : Packed p g) :
    Packed q (mapGraph ρ g) :=
  ⟨map_even all nd ρ h.even,supported h.attached a⟩

end Offline2087.Blocks
