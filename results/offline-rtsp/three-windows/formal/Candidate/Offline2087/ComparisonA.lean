import Candidate.Offline2087.Responsibilities
namespace Offline2087.Priority
open OnlineRTSP OnlineRTSP.Network Color Channel Offer Quota Island

namespace Request
variable {V : Type} [DecidableEq V] {q : Request V}
    {m : Fraction V V} {x y r v i : V} {e : ArcId V} {g : Graph V}
    {s : Slot} {B : Nat} {T : Rat}

variable {w : Edge V → Rat} {L : Family V}

theorem charged_nn (n : ∀ e, 0≤w e) (q : Request V) (i : V) (e : Edge V) :
    0 ≤ q.charged w i e := by rw [charged];split <;> first | exact Rat.le_refl | exact n _

namespace Valid
variable (a : q.Valid)
include a

theorem compete (n : ∀ e, 0≤w e) (h : q.Responsible L) :
    (q.run w (price w L)).isSome=true := by
  let cut := fun i => compact a.full (charged_nn n q i) q.data.home q.data.home (q.words L i)
  let t := fun i => Classical.choose (cut i)
  have bound (i) := Classical.choose_spec (cut i)
  let assign := fun x => Classical.choose (a.covers h x)
  have ok (x) := Classical.choose_spec (a.covers h x)
  have tour : q.data.Tours t assign q.maxCount :=
    ⟨fun i => (bound i).1,fun x => (ok x).1,
      fun x => .tail _ ((bound _).2.1 (ok x).2)⟩
  let cost₀ := sumOn q.data.axis.labels (fun i =>
    sumOn (Paint.closed q.data.home (t i)) (q.data.fee i))
  have z := a.data.implement (T:=cost₀) tour Rat.le_refl
  rw [a.present]
  refine ⟨q.data.witness t assign,z.resp,z.complete,z.cap,z.price,z.rooted,z.balanced,?_⟩
  apply Rat.le_trans _ (a.grouped n L)
  apply sumOn_mono;intro i _
  change pay (Network.complete q.vs) (Color.count (Paint.closed q.data.home (t i)))
    (q.charged w i) ≤ _
  rw [Color.recount a.full a.clean]
  exact (bound i).2.2

end Valid

def star (q : Request V) : Family V := q.vs.map fun x => (q.axis.late,[x])

theorem Valid.full_star (a : q.Valid) : q.Responsible q.star := by
  intro x
  have k := a.clock.latest (i:=q.start x) rfl
  exact ⟨_,List.mem_map.mpr ⟨x,a.full _,rfl⟩,.tail _ (.head _),Nat.le_trans (a.start x) (a.sorted k)⟩

theorem Valid.below (a : q.Valid) (n : ∀ e, 0≤w e) (h : q.Responsible L) :
    ∃ G, q.run w (price w L)=some G ∧ Forest q G ∧ sumOn G w≤price w L := by
  have v := a.compete n h
  have p := a.succeeds n (price w L)
  cases e : q.run w (price w L) with
  | none => rw [e] at v;contradiction
  | some G => rw [e] at p;exact ⟨_,rfl,p⟩

end Request
end Offline2087.Priority
