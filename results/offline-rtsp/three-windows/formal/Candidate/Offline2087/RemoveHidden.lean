import Candidate.Offline2087.Augment

namespace Offline2087.Comparison
open OnlineRTSP OnlineRTSP.Network Quota
variable {V : Type} [DecidableEq V] (d : Space V) (r : V) (p : List V)

def fromTo (x : V) (l : List V) := sumOn (moves x (l++[r])) (offer r p d)
theorem nn_offer (e : Edge V) : 0≤offer r p d e := by
  unfold offer;split
  · exact Rat.le_refl
  · exact d.pos ..

theorem cheaper (e : Edge V) : offer r p d e ≤ fare d e := by
  unfold offer;split
  · exact d.pos ..
  · exact Rat.le_refl

theorem join_unmarked {y : V} (hidden : ¬gate r p y) (x z : V) :
    offer r p d (x,z) ≤ offer r p d (x,y)+offer r p d (y,z) := by
  have e : offer r p d (x,y)=d.d x y := ite_eq_right (fun m => hidden m.2)
  have f : offer r p d (y,z)=d.d y z := ite_eq_right (fun m => hidden m.1)
  rw [e,f]
  exact Rat.le_trans (cheaper d r p _) (d.tri ..)

theorem from_step (x v : V) (l : List V) :
    fromTo d r p x (v::l)=offer r p d (x,v)+fromTo d r p v l := rfl

theorem smooth {y : V} (hidden : ¬gate r p y) (x : V) (l : List V) :
    fromTo d r p x l≤offer r p d (x,y)+fromTo d r p y l := by
  cases l with
  | nil =>
    change offer r p d (x,r)+0 ≤ offer r p d (x,y)+(offer r p d (y,r)+0)
    simp only [Rat.add_zero];exact join_unmarked d r p hidden x r
  | cons a l =>
    rw [from_step,from_step d r p y]
    have := join_unmarked d r p hidden x a;grind

theorem prune {f : V → Bool} (k : ∀ x, gate r p x → f x=true) (l : List V) (x : V) :
    fromTo d r p x (l.filter f) ≤ fromTo d r p x l := by
  induction l generalizing x with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    rw [List.filter_cons,from_step]
    have b := ih a
    split
    · rw [from_step];exact Rat.add_le_add_left.mpr b
    · next n =>
      have t := smooth d r p (y:=a) (fun q => n (k a q)) x (l.filter f)
      grind

theorem tour {f : V → Bool} (keep : ∀ x, gate r p x → f x=true)
    {vs : List V} {g : Graph V} (all : ∀ v, v ∈ vs)
    (nd : vs.Nodup) (k : ∀ x, odd x g=true → x ∈ p) (a : attached p g) :
    ∃ l : List V, l.length≤g.length+3*vs.length ∧
      (∀ x ∈ r::l, f x=true) ∧
      (∀ x ∈ p++vertices g, f x=true → x ∈ r::l) ∧
      sumOn (Paint.closed r l) (offer r p d) ≤ sumOn g (fare d) := by
  let t := vs.filter (fun x => decide (x ∈ p))
  have same (x : V) : x ∈ t ↔ x ∈ p := by simp [t,all]
  obtain ⟨l,b,m,c⟩ := walk d r all (nd.filter (fun x => decide (x ∈ p)))
    (fun x u => (same x).mpr (k x u)) (fun S v => a S (fun x q => v x ((same x).mpr q)))
  have u : offer r t d=offer r p d := funext (fun e => by simp only [offer,same])
  change sumOn _ (offer r t d)≤_ at c
  rw [u] at c
  refine ⟨l.filter f,Nat.le_trans (List.length_filter_le ..) b,?_,?_,
    Rat.le_trans (prune d r p keep l r) c⟩
  · intro x p
    rcases List.mem_cons.mp p with rfl|s
    · exact keep _ (.inl rfl)
    · exact (List.mem_filter.mp s).2
  · intro x v h
    have j : x ∈ t++vertices g := by simpa only [List.mem_append,same] using v
    rcases List.mem_cons.mp (m j) with rfl|s
    · exact .head _
    · exact .tail _ (List.mem_filter.mpr ⟨s,h⟩)
end Offline2087.Comparison
