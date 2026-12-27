import Candidate.Offline2087.PriceMass
namespace Offline2087.Channel.Layers
open OnlineRTSP OnlineRTSP.Network Distribution Offer

variable {V : Type} [DecidableEq V] (L : Layers V)
def invoice (cost : Edge V → Rat) (s : Slot) (e : Edge V) :=
  if L.actual s e.2 then 0 else cost e
def quote (cost : Edge V → Rat) (s : Slot) :=
  pay (Network.complete L.vs) (L.price s) (L.invoice cost s)
def actualCost (cost : Edge V → Rat) (a : Tape V) := sumOn a (fun i => cost (orient i))

variable {L} {l pre : List Slot} {s : Slot} {cost : Edge V → Rat}

theorem Balanced.marginal (h : L.Balanced) (e : L.slots=pre++s::l)
    (n : ∀ i, 0≤cost i) :
    Distribution.score (L.direct (s::l)) (actualCost cost) ≤
      L.quote cost s+Distribution.score (L.direct l) (actualCost cost) := by
  let R := L.out s l (L.direct l)
  have t := h.loop (pre:=pre++[s]) (l:=l) (by rw [e,List.append_assoc,List.singleton_append])
  obtain ⟨ok,keep,_⟩ := (h.step t e).result
  have preserve : score R (fun v => actualCost cost v.1)=score (L.direct l) (actualCost cost) := by
    have c := equal_price keep.prior (actualCost cost)
    rw [Split.old,Split.old,Split.seed,mapped_score,mapped_score,mapped_score] at c
    exact c
  have b (v : Split.Entry (Tape V) V) :
      actualCost cost (Channel.append L.vs s v)=sumOn v.2 cost + actualCost cost v.1 := by
    rw [actualCost,Channel.append,sum_append,sum_map]
    simp only [direction,actualCost]
  have exactStep : score R (fun v => sumOn v.2 cost) =
      score R (fun v => sumOn v.2 (L.invoice cost s)) := by
    apply sumOn_congr
    intro v m
    apply congrArg (fun y => v.2*y)
    apply sumOn_congr
    intro i k
    have m₀ := ((ok.rooted v m).ends k).2.2
    have neg : L.actual s i.2=false := by
      simp only [base,rootAt,List.any_cons] at m₀;grind
    rw [invoice,neg];rfl
  have split : score (L.direct (s::l)) (actualCost cost)=
      score R (fun v => sumOn v.2 (L.invoice cost s))+score (L.direct l) (actualCost cost) := by
    rw [direct,next,mapped_score]
    simp only [b]
    rw [price_add,exactStep,preserve]
  rw [split]
  apply Rat.add_le_add_right.mpr
  rw [score_keys R Prod.snd (L.invoice cost s) (simple_edges h.clean)
    (fun w m => ⟨(ok.rooted _ m).clean,fun _ _ => Stored.all_edges L.vs h.full _⟩)]
  apply sumOn_mono
  intro i _
  exact Rat.mul_le_mul_of_nonneg_right (ok.cost i) (by unfold invoice;split;exact Rat.le_refl;exact n _)

theorem Balanced.fees (h : L.Balanced) (e : L.slots=pre++l)
    (n : ∀ i, 0≤cost i) :
    score (L.direct l) (actualCost cost) ≤ sumOn l (L.quote cost) := by
  induction l generalizing pre with
  | nil => change (1:Rat)*0+0 ≤ 0;grind
  | cons s l ih =>
    have v := ih (pre:=pre++[s]) (by rw [e,List.append_assoc,List.singleton_append])
    change _ ≤ L.quote cost s+sumOn l (L.quote cost)
    exact Rat.le_trans (h.marginal e n) (Rat.add_le_add_left.mpr v)

def best (L : Layers V) (cost : Edge V → Rat) :=
  let r := L.direct L.slots
  cheapest (fun x => actualCost cost x.1) (r.headD ([],0)) r

theorem Balanced.best (h : L.Balanced) (n : ∀ i, 0≤cost i) :
    L.best cost ∈ L.direct L.slots ∧ actualCost cost (L.best cost).1 ≤ sumOn L.slots (L.quote cost) := by
  let r := L.direct L.slots
  have k := (h.loop (pre:=[]) (l:=L.slots) rfl).norm
  have nr : normalized r := k
  let v := L.best cost
  have q : r.headD ([],0) ∈ r := by
    have t := nr.2
    generalize r=l at t ⊢
    cases l with
    | nil => change (0:Rat)=1 at t;grind
    | cons a l => exact .head _
  have m : v ∈ r.headD ([],0)::r := cheapest_mem ..
  have in₀ : v ∈ r := (List.mem_cons.mp m).elim (fun e => e.symm ▸ q) id
  refine ⟨in₀,?_⟩
  have a := h.fees (pre:=[]) (l:=L.slots) rfl n
  apply Rat.le_trans _ a
  have s : score r (fun _ => actualCost cost v.1)=actualCost cost v.1 := by
    rw [score_const,nr.2,Rat.one_mul]
  change actualCost cost v.1 ≤ score r (actualCost cost)
  rw [←s]
  apply sumOn_mono
  intro x k
  exact Rat.mul_le_mul_of_nonneg_left
    (cheapest_le (fun z => actualCost cost z.1) (r.headD ([],0)) r (.tail _ k))
    (Rat.le_of_lt (nr.1 _ k))
end Offline2087.Channel.Layers
