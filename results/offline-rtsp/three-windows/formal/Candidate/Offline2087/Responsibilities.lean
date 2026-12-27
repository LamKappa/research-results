import Candidate.Offline2087.PriorityCap
import Candidate.Offline2087.Shorten
import Candidate.Offline2087.ReturnWitness
namespace Offline2087.Priority
open OnlineRTSP OnlineRTSP.Network Color Channel Offer Quota Island

abbrev Part (V : Type) := V × List V
abbrev Family (V : Type) := List (Part V)

namespace Request
variable {V : Type} [DecidableEq V] (q : Request V)
def Responsible (L : Family V) := ∀ x, ∃ t ∈ L, x ∈ t.1::t.2 ∧ q.need x≤q.level t.1
def charge (w : Edge V → Rat) (t : Part V) := Priority.length w t.1 t.2
def price (w : Edge V → Rat) (L : Family V) := sumOn L (charge w)
def sectionOf (i : V) (l : List V) := [i] ++ l ++ [q.data.home]
def words (L : Family V) (i : V) :=
  (L.filter fun v => decide (v.1=i)).flatMap (fun v => q.sectionOf i v.2)

variable {q} {L : Family V} {w : Edge V → Rat} {i : V} {x : V}
namespace Valid
variable (a : q.Valid)
include a

theorem late (i : V) : q.data.usable i q.data.home=true :=
  (a.usable ..).mpr (a.clock.latest (i:=i) rfl)

theorem part_cost (n : ∀ e, 0≤w e) (i : V) (l : List V) :
    walk (q.charged w i) i q.data.home l ≤ Priority.length w i l := by
  let f := q.charged w i
  have back (x : V) : f (x,q.data.home)=0 := ite_eq_left (a.late i)
  have t : Priority.length f i l≤Priority.length w i l := by
    apply sumOn_mono;intro e _;unfold f charged;split
    · exact n _
    · exact Rat.le_refl
  rw [walk,length_append]
  change Priority.length f i l+(f (endpoint i l,q.data.home)+0)≤_
  rw [back,Rat.add_zero,Rat.add_zero];exact t

theorem append_path (n : ∀ e, 0≤w e) (i : V) (l t : List V) :
    walk (q.charged w i) q.data.home q.data.home (q.sectionOf i l++t) ≤
      Priority.length w i l + walk (q.charged w i) q.data.home q.data.home t := by
  let f := q.charged w i
  have empty : f (q.data.home,i)=0 := ite_eq_left ((a.usable i i).mpr (Nat.le_refl _))
  change f (q.data.home,i)+walk f i q.data.home ((l++[q.data.home])++t)≤_
  rw [empty,Rat.zero_add,List.append_assoc,List.singleton_append,walk_join]
  exact Rat.add_le_add_right.mpr (a.part_cost n _ _)

theorem word_fee (n : ∀ e, 0≤w e) (i : V) (L : Family V) :
    walk (q.charged w i) q.data.home q.data.home (q.words L i) ≤
      sumOn L (fun t => if t.1=i then charge w t else 0) := by
  induction L with
  | nil =>
    change q.charged w i (q.data.home,q.data.home)+0≤0
    rw [charged,ite_eq_left (a.late _),Rat.add_zero];exact Rat.le_refl
  | cons t L ih =>
    change _ ≤ (if t.1=i then charge w t else 0)+sumOn L _
    by_cases m : t.1=i
    · rw [ite_eq_left m,words,List.filter_cons,ite_eq_left (decide_eq_true m),List.flatMap_cons]
      have v := a.append_path n i t.2 (q.words L i)
      rw [charge,m]
      exact Rat.le_trans v (Rat.add_le_add_left.mpr ih)
    · rw [ite_eq_right m,Rat.zero_add]
      simpa only [words,List.filter_cons,decide_eq_true_eq,ite_eq_right m] using ih

theorem grouped (n : ∀ e, 0≤w e) (L : Family V) :
    sumOn q.axis.labels (fun i => walk (q.charged w i) q.data.home q.data.home (q.words L i))≤
      price w L := by
  apply Rat.le_trans (sumOn_mono _ (fun i _ => a.word_fee n i L))
  rw [commute q.axis.labels L (fun i t => if t.1=i then charge w t else 0)]
  apply sumOn_mono;intro t _
  rw [Payment.sum_one a.clock.clean (a.clock.full t.1) (fun _ => charge w t)]
  exact Rat.le_refl

theorem covers (h : q.Responsible L) (x : V) :
    ∃ i, q.data.eligible i x=true ∧ x∈q.words L i := by
  obtain ⟨t,m,q₀,v⟩ := h x
  refine ⟨t.1,?_,List.mem_flatMap.mpr
    ⟨t,List.mem_filter.mpr ⟨m,decide_eq_true rfl⟩,List.mem_append_left _ q₀⟩⟩
  have k := (a.compat v).2
  rw [Recovery.eligible,Bool.and_eq_true]
  exact ⟨rfl,decide_eq_true k⟩
end Valid
end Request
end Offline2087.Priority
