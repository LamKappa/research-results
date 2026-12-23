import Candidate.TravelState
namespace OnlineRTSP.Bit
open Stack
variable {k : Nat}

def offDepot (r : Calendar k) : Site k → Rat
  | none => 0
  | some i => r i

theorem admissible (r : Calendar k) (u : Owed k) (x : Site k) (b : Rat) :
    (if (u.any fun v => decide (tagSite (some v) = tagSite x)) &&
      decide (offDepot r x ≤ b) then tagSite x else 0) =
    tagSite (admit r u x b) := by
  cases x with
  | none => simp [tagSite,admit]
  | some i =>
    rw [offDepot]
    simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,tag_eq,Option.some.injEq,
      admit,exists_eq_right]
    split <;> rfl

theorem remaining (u : Owed k) (nd : u.Nodup) (x : Site k) :
    u.filter (fun v => !decide (tagSite (some v)=tagSite x)) = debit u x := by
  cases x with
  | none => simp [debit,tag_eq]
  | some i =>
    rw [debit,nd.erase_eq_filter]
    apply List.filter_congr
    intro j _
    apply Bool.eq_iff_iff.mpr;simp [tag_eq]

theorem booked (d : Data k) (r : Calendar k) (t : Rat) (x : Site k) :
    (if decide (tagSite x=0) then t else
      max t (offDepot r x) + offDepot d.work x)=readyToLeave d r t x := by
  cases x <;> simp [tagSite,offDepot,readyToLeave]

theorem visit_bits (d : Data k) (r : Calendar k) (x : Site k) (t b : Rat) (i y : Site k) :
    let leg := (depart d r x t b i,tagSite y*2)
    let job := (max t (offDepot r i),(tagSite i-1)*2+1)
    (if decide (tagSite i=0) then [leg] else [job,leg])=entries (visit d r x t b i y) := by
  cases i with
  | none => rfl
  | some j =>
    simp [entries,visit,offDepot,tagSite,flatAction,tagAct]

variable {I : Type} {n m : I → Nat} {s : I → Expr} {d : ∀ i, Data (m i)}
    {r : ∀ i, Calendar (m i)} {x y : ∀ i, Site (m i)} {u : ∀ i, Owed (m i)}
    {b t : I → Rat}

theorem Access.stamp (h : Access n s m d r) (a : Ready n s (fun i => tagSite (x i))) :
    Ready n s (fun i => offDepot (r i) (x i)) := by
  apply ((a.const 0).cons h.dates).indexOf a (a.const 0)
  intro i
  cases x i with
  | none => rfl
  | some j => rw [tagSite,List.getElem?_cons_succ,List.getElem?_map,fin_loc];rfl

theorem Access.allow (h : Access n s m d r) (a : Ready n s (fun i => tagSite (x i)))
    (due : Display n s u (fun _ => Fin.val)) (v : Ready n s b) :
    Ready n s (fun i => tagSite (admit (r i) (u i) (x i) (b i))) := by
  have hit := due.any (fun i j => decide (tagSite (some j)=tagSite (x i)))
    (fun j p => j.toSite.eq (a.pull Visit.i p))
  exact ((hit.and ((h.stamp a).ratLe v)).ite a (a.const 0)).same (fun _ => admissible ..)

theorem debit_bits (due : Display n s u (fun _ => Fin.val))
    (nd : ∀ i, (u i).Nodup) (a : Ready n s (fun i => tagSite (x i))) :
    Display n s (fun i => debit (u i) (x i)) (fun _ => Fin.val) := by
  have rem := due.select (fun i j => !decide (tagSite (some j)=tagSite (x i)))
    (fun j p => (j.toSite.eq (a.pull Visit.i p)).not)
  simp only [remaining _ (nd _)] at rem
  exact rem

theorem Access.leaving (h : Access n s m d r) (a : Ready n s (fun i => tagSite (x i)))
    (p : Ready n s t) : Ready n s (fun i => readyToLeave (d i) (r i) (t i) (x i)) := by
  have w : Ready n s (fun i => offDepot (d i).work (x i)) :=
    (h.workAt a).same (fun i => by cases x i <;> rfl)
  exact (a.zero.ite p ((p.ratMax (h.stamp a)).ratAdd w)).same (fun _ => booked ..)

theorem Access.drive (h : Access n s m d r) {p : ∀ i, Car (m i)}
    {e : ∀ i, Record (Site (m i))}
    (nd : ∀ i, (p i).owed.Nodup)
    (old : Ready n s (fun i => poseBits (p i))) (a : Ready n s (fun i => flatLeg (e i))) :
    Ready n s (fun i => poseBits (Bit.drive (d i) (r i) (p i) (e i))) := by
  have x : Ready n s (fun i => tagSite (p i).place) := old.fst
  have y : Ready n s (fun i => tagSite (e i).item) := a.snd
  have t := old.snd.fst
  have due : Display n s (fun i => (p i).owed) (fun _ => Fin.val) := old.snd.snd.fst
  have take := h.allow x due a.fst
  have when := (a.fst.ratAdd (h.halfAt x)).ratMax (h.leaving take t)
  have now := when.ratAdd (h.price x y)
  have left := debit_bits due nd take
  have go := when.pair (y.mul (a.const 2))
  have job := (t.ratMax (h.stamp take)).pair
    (((take.sub (a.const 1)).mul (a.const 2)).add (a.const 1))
  have one := go.cons (a.nil _)
  have record := take.zero.ite one (job.cons one)
  have result := old.snd.snd.snd.append record
  apply (y.pair (now.pair (left.values.pair result))).same
  intro i
  simp only [poseBits,Bit.drive,entries,List.map_append]
  exact congrArg (fun v => (tagSite (e i).item,_,_,entries (p i).log++v)) (visit_bits ..)

end OnlineRTSP.Bit
