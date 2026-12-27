import Candidate.Offline2087.Outer

namespace Offline2087.Mix
open OnlineRTSP OnlineRTSP.Network
variable {A B : Type}

def combine (a : Mix A) (b : A → Mix B) : Mix (A × B) where
  rows := a.rows.flatMap (fun x => (b x).rows.map (Prod.mk x))
  weight v := a.weight v.1*(b v.1).weight v.2
  nn := by
    intro v m
    obtain ⟨x,h,k⟩ := List.mem_flatMap.mp m
    obtain ⟨y,n,rfl⟩ := List.mem_map.mp k
    exact Rat.mul_nonneg (a.nn x h) ((b x).nn y n)
  total := by
    rw [sum_flat]
    apply Eq.trans _ a.total
    apply sumOn_congr;intro x _
    rw [sum_map]
    change sumOn (b x).rows (fun y => a.weight x*(b x).weight y)=_
    rw [sum_left,(b x).total,Rat.mul_one]

theorem combine_mem (a : Mix A) (b : A → Mix B) (v : A × B) :
    v ∈ (a.combine b).rows ↔ v.1 ∈ a.rows ∧ v.2 ∈ (b v.1).rows := by
  rcases v with ⟨x,y⟩
  simp only [combine,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,u,_,k,rfl,rfl⟩;exact ⟨u,k⟩
  · rintro ⟨u,k⟩;exact ⟨_,u,_,k,rfl,rfl⟩

theorem combine_avg (a : Mix A) (b : A → Mix B) (f : A × B → Rat) :
    (a.combine b).avg f = a.avg (fun x => (b x).avg (fun y => f (x,y))) := by
  unfold avg combine
  dsimp only;rw [sum_flat];apply sumOn_congr;intro x _
  rw [sum_map,←sum_left]
  exact sumOn_congr _ (fun _ _ => Rat.mul_assoc ..)

theorem combine_prob (a : Mix A) (b : A → Mix B) (f : A × B → Bool) :
    (a.combine b).prob f = a.avg (fun x => (b x).prob (fun y => f (x,y))) :=
  a.combine_avg b (fun v => if f v then 1 else 0)

theorem combine_bound (a : Mix A) (b : A → Mix B)
    (f : A × B → Bool) (live : A → Bool) (u : Rat)
    (price : ∀ x ∈ a.rows, (b x).prob (fun y => f (x,y)) ≤ if live x then u else 0) :
    (a.combine b).prob f ≤ a.prob live*u := by
  rw [combine_prob];exact a.two_steps b (fun x y => f (x,y)) live u price

theorem impossible (a : Mix A) (f : A → Bool) (h : ∀ x ∈ a.rows, f x=false) :
    a.prob f=0 := by
  unfold prob
  rw [a.agree (g:=fun _ => 0) (fun x m => by rw [h x m];rfl),a.const]

end Offline2087.Mix

namespace Offline2087.Circle
open Offer
variable {B : Type} {l : List Rat} {H p σ c : Rat} {h : 0<H}

theorem events (a : p≤H) (z : 0≤p) (u : 0≤σ) (big : Tail.a≤H)
    (cs : ∀ x ∈ labelCuts σ, breaks H p x ⊆ l)
    (b : Cell → Mix B) (f : Cell × B → Bool)
    (capacity : ∀ t ∈ (random H h l).rows, (b t).prob (fun y => f (t,y)) ≤ c)
    (blocked : ∀ t ∈ (random H h l).rows, onTime σ (atPhase H p t)=true →
      ∀ y ∈ (b t).rows, f (t,y)=false) (i : Nat) :
    let μ := (random H h l).combine b
    μ.prob f ≤ c*basic i H σ ∧
      μ.prob (fun x => f x && !(rear (atPhase H p x.1))) ≤ c*last H := by
  constructor
  · have z₀ := insufficient h big u z a cs i
    rw [←z₀,Rat.mul_comm]
    apply Mix.combine_bound
    intro t s
    split
    · exact capacity _ s
    · next j =>
      have k := blocked _ s (by grind)
      rw [(b t).impossible _ k];exact Rat.le_refl
  · have z₀ := rear_miss h big z a cs
    rw [←z₀,Rat.mul_comm]
    apply Mix.combine_bound
    intro t s
    by_cases w : rear (atPhase H p t)=true
    · have d : (!rear (atPhase H p t))≠true := by simp [w]
      rw [ite_eq_right d]
      rw [(b t).impossible _ (by intro x _;simp [w])]
      exact Rat.le_refl
    · have d : (!rear (atPhase H p t))=true := by grind
      rw [ite_eq_left d]
      exact Rat.le_trans ((b t).prob_mono (fun _ _ h => (Bool.and_eq_true _ _ |>.mp h).1))
        (capacity _ s)
end Offline2087.Circle
