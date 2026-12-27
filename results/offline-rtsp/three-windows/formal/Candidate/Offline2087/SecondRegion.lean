import Candidate.Offline2087.SecondUnit
import Candidate.Offline2087.LocalMethod
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

namespace Region
section
variable {C V : Type} [DecidableEq V] [DecidableEq C]
    (b : Region C V) (K N M B : Nat) (z : Post C V)
def primaryF (u : List Nat) :=
  if 0 < b.volume u then
    ((b.town u).recurring B).toList.map (fun l =>
      b.finish z (mapRide b.project (Stored.lookup [] l)))
  else []
def generateF :=
  (choices (tags b.f) K).flatMap fun z =>
    b.crude z::(choices (List.range (B*N+1)) M).flatMap (b.primaryF B z)
end

variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {b : Region C V} {g : Routes C V} {q : Post C V} {u : List Nat}
    {i j : C} {x y : V} {e : Edge V} {B K M N : Nat}
theorem Given.basicF (h : b.Given g N M B) (k : b.p.length≤K)
    (m : (M:Rat)≤bucket) (t : b.P≤2*Blocks.total b.f g) :
    Offers b.f b.area b.p g (b.generateF K N M B) initial := by
  obtain ⟨v,a⟩ := h.crude m t
  have z : target b.f g ∈ choices (tags b.f) K :=
    choices_iff.mpr ⟨fun _ _ => h.grid.toRegular.marker _,
      Nat.le_trans (h.legal.costume h.grid.toRegular) k⟩
  exact ⟨_,List.mem_flatMap.mpr ⟨_,z,.head _⟩,v,a⟩

theorem Given.primaryF (h : b.Given g N M B) (k : b.p.length≤K)
    (m : (M:Rat)≤bucket) (small : b.P≤2*precision*Blocks.total b.f g) :
    Offers b.f b.area b.p g (b.generateF K N M B) targetGamma := by
  by_cases paid : 0<Blocks.total b.f g
  · have large : 0<b.volume (b.vector g) := by rw [h.whole];exact paid
    obtain ⟨_,a⟩ := h.comparison
    obtain ⟨w,c,v⟩ := Town.Ready.recurring _ (h.setup.ready large) a
    obtain ⟨t,p⟩ := h.direct small m paid v
    have z : target b.f g ∈ choices (tags b.f) K :=
      choices_iff.mpr ⟨fun _ _ => h.grid.toRegular.marker _,
        Nat.le_trans (h.legal.costume h.grid.toRegular) k⟩
    refine ⟨_,?_,t,p⟩
    apply List.mem_flatMap.mpr
    refine ⟨_,z,.tail _ (List.mem_flatMap.mpr ⟨_,h.listed,?_⟩)⟩
    rw [Region.primaryF,ite_eq_left large]
    exact List.mem_map.mpr ⟨w,Option.mem_toList.mpr c,rfl⟩
  · have z : Blocks.total b.f g=0 := by have t : 0≤Blocks.total b.f g := amount_nn ..;grind
    obtain ⟨w,n,a,p⟩ := h.basicF k m (by rw [z] at small ⊢;grind)
    exact ⟨w,n,a,fun i => by have q := p i;rw [z] at q ⊢;grind⟩
end Region

section
variable {C V : Type} [DecidableEq V] [DecidableEq C]
    (f : Field C V) (S : Side V) (N M B K : Nat)
def localRowsF (f : Field C V) (N M B K : Nat) (S : Side V) :=
  (choices (permitted f S) K).flatMap fun p =>
    p.flatMap fun t => (Region.mk f S p t).generateF K N M B
end

variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {f : Field C V} {g h b : Routes C V} {S T : Side V} {p q : Post C V}
    {i j : C} {x y : V} {e : C × Edge V} {u : Edge V}
    {K Q : Nat} {A : Rat}
variable {P : Query C V} {B N M : Nat} {L : List (Rent.Payment V)}
    {r : Book C V} {γ : Rat} {l : List (Side V)} {a : Ground V}

theorem base_okF (v : Grid f N M) (m : (M:Rat)≤bucket) (B : Nat) :
    LocalMethod f B (localRowsF f N M B) := by
  intro K T p g p₀ k y ne
  cases p with
  | nil => contradiction
  | cons a p =>
    let b := Region.mk f T (a::p) a
    have h : b.Given g N M B :=
      ⟨⟨v.toRegular,p₀.posts,.head _⟩,v,p₀,y⟩
    have f₀ : a::p∈choices (permitted f T) K :=
      choices_iff.mpr ⟨fun _ t => List.mem_filter.mpr ⟨v.toRegular.marker _,p₀.posts _ t⟩,k⟩
    have subset : b.generateF K N M B⊆localRowsF f N M B K T :=
      fun _ n => List.mem_flatMap.mpr ⟨_,f₀,List.mem_flatMap.mpr ⟨a,.head _,n⟩⟩
    exact ⟨b.geometry,h.setup.survey k,fun u => offer_impl (h.basicF k m u) subset,
      fun u => offer_impl (h.primaryF k m u) subset⟩

def secondRows {C V : Type} [DecidableEq V] [DecidableEq C] (f : Field C V)
    (N M B K : Nat) := improve f N M (localRowsF f N M B) rounds K

theorem universalF (v : Grid f N M) (m : (M:Rat)≤bucket) (B K : Nat) :
    Sufficient f targetGamma B K (secondRows f N M B K) :=
  all_steps v (base_okF v m B) K
end Offline2087.Blocks

