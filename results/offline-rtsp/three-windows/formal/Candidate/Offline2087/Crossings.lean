import Candidate.Offline2087.RentTree

namespace Offline2087
open OnlineRTSP OnlineRTSP.Network
abbrev Routes (C V : Type) := List (C × Edge V)
abbrev Post (C V : Type) := List (C × V)
namespace Rent
variable {C V : Type}
def amount (d : Space V) (g : Routes C V) := sumOn g (fun e => fare d e.2)
def localIn (X : List V) (g : Routes C V) := ∀ e∈g, Within X e.2
def hits (g : Routes C V) (s : V → Bool) := g.filter fun e => crosses s e.2
def cutMany (g : Routes C V) (q : Nat) (s : Payment V) :=
  decide (q<(hits g s.side).length)
def active (g : Routes C V) (q : Nat) (l : List (Payment V)) :=
  l.filter fun s => !(cutMany g q s)
def separatedBy (l : List (Payment V)) (e : Edge V) := l.any fun s => crosses s.side e
def value (d : Space V) (g : Routes C V) (l : List (Payment V)) :=
  sumOn g (fun e => if separatedBy l e.2 then fare d e.2 else 0)
def Rentable (d : Space V) (g : Routes C V) (l : List (Payment V)) :=
  (∀ s ∈ l, 0≤s.weight) ∧ ∀ e ∈ g, load l e.2 ≤ fare d e.2

theorem filter_sum {A : Type} (l : List A) (f : A → Rat) (p : A → Bool) :
    sumOn (l.filter p) f=sumOn l (fun x => if p x then f x else 0) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change _=(if p x then f x else 0)+sumOn l _
    rw [List.filter_cons];split
    · exact congrArg (f x+·) ih
    · rw [Rat.zero_add];exact ih

theorem incidence (g : Routes C V) (l : List (Payment V)) :
    sumOn l (fun s => ((hits g s.side).length:Rat)*s.weight) =
    sumOn g (fun e => load l e.2) := by
  have k (s : Payment V) :
      ((hits g s.side).length:Rat)*s.weight=
        sumOn g (fun e => if crosses s.side e.2 then s.weight else 0) := by
    rw [←sumOn_constant,hits,filter_sum]
  simp only [k]
  exact commute l g (fun s e => if crosses s.side e.2 then s.weight else 0)

theorem split_total (l : List (Payment V)) (p : Payment V → Bool) :
    total (l.filter p)+total (l.filter (fun x => !p x))=total l := by
  rw [total,total,filter_sum,filter_sum,←sumOn_add]
  apply sumOn_congr;intro x _
  split <;> grind

variable {d : Space V} {g : Routes C V} {l : List (Payment V)}
theorem Rentable.sub (v : Rentable d g l) (p : Payment V → Bool) :
    Rentable d g (l.filter p) := by
  refine ⟨fun s m => v.1 _ (List.mem_filter.mp m).1,?_⟩
  intro e m;apply Rat.le_trans _ (v.2 e m)
  rw [load,filter_sum]
  apply sumOn_mono;intro s k;have := v.1 _ k
  split <;> grind

theorem Rentable.gross (v : Rentable d g l) :
    sumOn l (fun s => ((hits g s.side).length:Rat)*s.weight) ≤ amount d g :=
  by rw [incidence];exact sumOn_mono _ v.2

theorem Rentable.funded (v : Rentable d g l) (k : ∀ s∈l, 0<(hits g s.side).length) :
    total l≤value d g l := by
  refine Rat.le_trans (b:=sumOn l (fun s => ((hits g s.side).length:Rat)*s.weight)) ?_ ?_
  · apply sumOn_mono
    intro s m
    have u := Rat.natCast_le_natCast.mpr (show 1≤(hits g s.side).length from k s m)
    rw [Rat.natCast_ofNat] at u
    have a := Rat.mul_le_mul_of_nonneg_right u (v.1 _ m)
    rw [Rat.one_mul] at a;exact a
  · rw [incidence]
    apply sumOn_mono;intro e m
    split
    · exact v.2 _ m
    · next t =>
      have z : load l e.2=0 := by
        apply Eq.trans _ (all_zero l)
        apply sumOn_congr;intro s k
        exact ite_eq_right (fun x => t (List.any_eq_true.mpr ⟨s,k,x⟩))
      rw [z];exact Rat.le_refl

theorem value_le (d : Space V) (g : Routes C V) (l : List (Payment V)) :
    value d g l ≤ amount d g := by
  apply sumOn_mono;intro e _
  split
  · exact Rat.le_refl
  · exact d.pos ..

theorem Rentable.heavy (v : Rentable d g l) (q : Nat) :
    (q:Rat)*total (l.filter (cutMany g q))≤amount d g := by
  have k := v.sub (cutMany g q)
  apply Rat.le_trans _ k.gross
  rw [total,←sum_left]
  apply sumOn_mono;intro s m
  have t : q<(hits g s.side).length := of_decide_eq_true (List.mem_filter.mp m).2
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (k.1 _ m)
end Rent
end Offline2087
