import Candidate.ErrorCarry
import Candidate.VisitWindow
namespace OnlineRTSP.Advance
open Network Deterministic Listing
variable {V : Type} [DecidableEq V] {d : Space V} {pool vs left done : List V}
    {o x y : V} {u v : List V × List V} {r r' : V → Rat}
    {F R L P D B S N Z W H K G Y X q c p a w time now : Rat}
    {inside : Bool} {plan : Option (List V × List V)}
variable {se : List (Geo.Ball V)} {s t : Geo.Stage V}
    {line taken X : List V} {parts rem pairs paid : V→List V}
    {lots : V→Lot} {over : V→Rat} {entry : Test} {z : Record16} {head : Bool} {C : Rat}
variable {served selected pre own P Q post pure delayed : List V} {tag : V→Bool}
    {trial : V→List V × List V} {mark : V→Rat} {stamp : V→Rat} {i j : V} {J : Nat}

def updated (done X : List V) (tag : V→Bool) := done++X.filter tag

def transfer (x : V) (old : List V) (checked : Bool) (v : List V×List V) :=
  (if checked && decide (x∉old) then [x] else [])++v.1

def finishable (done taken : List V) (left : V→List V) (tag : V→Bool)
    (trial : V→List V×List V) (x : V) :=
  if x∈taken then (if x∈done then [] else [x])++left x else transfer x done (tag x) (trial x)

def nextRing (taken : List V) (trial : V→List V×List V) (x : V) :=
  if x∈taken then [] else (trial x).2

def extraPaid (d : Space V) (taken : List V) (lots : V→Lot) (trial : V→List V×List V) (x : V) :=
  if x∈taken then (lots x).capped else Refill.gap (via d x x (trial x).1) (lots x).bid

def beforeWork (d : Space V) (done taken : List V) (left : V→List V)
    (tag : V→Bool) (lots : V→Lot) (trial : V→List V×List V) (x : V) : Task V :=
  (finishable done taken left tag trial x,elapsed lots (extraPaid d taken lots trial) x)

theorem transfer_split (m : x∈X) (t : (u.1++u.2).Perm left) (tag : V→Bool) (done : List V) :
    (transfer x done (tag x) u++promises (decide (x∉updated done X tag)) x u.2).Perm
      ((if x∈done then [] else [x])++left) := by
  have fresh : x∈updated done X tag ↔ x∈done ∨ tag x=true := by simp [updated,m]
  by_cases seen : x∈done
  · simp [transfer,seen,fresh,promises,centerList,t]
  · cases e : tag x
    · have z : (u.1++[x]).Perm ([x]++u.1) := List.perm_append_comm
      have q := (z.append_right u.2)
      simp only [List.append_assoc] at q
      have p := q.trans (t.append_left [x])
      simpa [transfer,promises,centerList,fresh,e,seen] using p
    · simpa [transfer,promises,centerList,fresh,e,seen] using (t.append_left [x])

theorem transfer_dist (d : Space V) (x : V) (done : List V) (flag : Bool) (v : List V×List V) :
    via d x x (transfer x done flag v)=via d x x v.1 := by
  unfold transfer;split
  · rw [List.cons_append,List.nil_append,via_step,d.diag,Rat.zero_add]
  · rfl

structure Apportion (d : Space V) (X taken line : List V) (parts left : V→List V) (lots : V→Lot)
    (trial : V→List V×List V) : Prop where
  order : (taken++line).Perm X
  single : X.Nodup
  valid : ∀ x∈X,(lots x).Valid
  matchL : ∀ x∈X,(lots x).before=via d x x (left x)
  work : ∀ x∈line, ((trial x).1++(trial x).2).Perm (left x)
  limit : ∀ x∈line, Excursion.outlay d x (lots x).bid (trial x)≤
       (lots x).capped+4*ringGap d parts x

variable {need : V→List V}

omit [DecidableEq V] in
theorem Apportion.isolate (h : Apportion d X taken line parts need lots trial) (lo : x∈line) :
    x∉taken := by
  have n := (List.nodup_append.mp (h.order.symm.nodup h.single)).2.2
  exact fun m => n x m x lo rfl

theorem Apportion.assigned (h : Apportion d X taken line parts (Geo.collectLeft d se t pairs)
    lots trial) (done : List V) (tag : V→Bool) :
    Geo.Assignment d se t X done (updated done X tag) pairs
      (finishable done taken (Geo.collectLeft d se t pairs) tag trial) (nextRing taken trial) taken line := by
  refine ⟨h.order,?_,?_,?_⟩
  · intro x m
    rw [finishable,ite_eq_left m];exact List.Perm.refl _
  · intro x m
    rw [nextRing,ite_eq_right (h.isolate m)]
    exact fun _ v => (h.work x m).subset (List.mem_append_right _ v)
  · intro x m
    rw [finishable,nextRing,ite_eq_right (h.isolate m),ite_eq_right (h.isolate m)]
    exact transfer_split (h.order.subset (List.mem_append_right _ m)) (h.work x m) tag done

end OnlineRTSP.Advance

