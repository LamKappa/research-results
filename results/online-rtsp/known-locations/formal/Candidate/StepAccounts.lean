import Candidate.OuterClosure
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}
variable {x y o : V} {K : Rat} {l : List V}


def billAt (d : Space V) (se : List (Ball V)) (t : Stage V)
    (x : V) (p : Rat) (a : Ball V) := if house d se t x=some a then p else 0

def insideBill (d : Space V) (se : List (Ball V)) (t : Stage V) (e : Edge V) :=
  if sameCell d se t e.1 e.2 then fare d e else 0

def outsideBill (d : Space V) (se : List (Ball V)) (t : Stage V) (e : Edge V) :=
  if sameCell d se t e.1 e.2 then 0 else fare d e

def displacement (d : Space V) (se : List (Ball V)) (s t : Stage V)
    (o x : V) (a : Ball V) := billAt d se t x (d.d x (project d se s o x)) a

def internalBill (d : Space V) (se : List (Ball V)) (t : Stage V) (e : Edge V) :=
  billAt d se t e.1 (insideBill d se t e)

def repairBill (d : Space V) (se : List (Ball V)) (s t : Stage V) (o : V)
    (e : Edge V) (a : Ball V) :=
  if sameCell d se t e.1 e.2 then 0 else
    displacement d se s t o e.1 a+displacement d se s t o e.2 a

theorem inner_item (d : Space V) (se : List (Ball V)) (s t : Stage V) (o : V)
    (e : Edge V) (a : Ball V) :
    sumOn (innerEdge d se s t o a e) (fare d) =
      internalBill d se t e a + repairBill d se s t o e a := by
  simp only [innerEdge,internalBill,billAt,insideBill,repairBill,displacement]
  have y := d.symm (project d se s o e.2) e.2
  by_cases h : sameCell d se t e.1 e.2=true
  · obtain ⟨b,m,k⟩ := together.mp h
    simp only [h,ite_true,m,k,Option.some.injEq]
    split <;> simp [sumOn,fare,Rat.add_zero]
  · have n : ¬(house d se t e.1=some a ∧ house d se t e.2=some a) :=
      fun z => h (together.mpr ⟨_,z.1,z.2⟩)
    simp only [h]
    split <;> split <;> simp only [sumOn,List.foldr_nil,List.foldr_cons,fare] <;> grind

theorem sum_at (e : Basis pool se) (ok : Valid d se t) {b : Ball V}
    (h : house d se t x=some b) (p : Rat) :
    sumOn (labelList se t) (billAt d se t x p) = p := by
  have step : billAt d se t x p=fun a => if b=a then p else 0 := by
    funext a;simp [billAt,h]
  rw [step];exact isolate (ok.label h) (e.simple.filter _) (fun _ => p)

theorem sum_inside (e : Basis pool se) (h : Valid d se t) (p : Edge V) :
    sumOn (labelList se t) (internalBill d se t p) = insideBill d se t p := by
  rw [internalBill]
  cases z : house d se t p.1 with
  | some b => exact sum_at e h z _
  | none =>
    have f : ∀ a, billAt d se t p.1 (insideBill d se t p) a=0 := by intro a;simp [billAt,z]
    rw [sumOn_congr _ (fun a _ => f a),all_zero];simp [insideBill,sameCell,z]

theorem sum_displacement (e : Basis pool se) (u : Station d se s) (v : Station d se t)
    (after : Later se s t) (x o : V) :
    sumOn (labelList se t) (displacement d se s t o x)=d.d x (project d se s o x) := by
  unfold displacement
  cases z : house d se t x with
  | some b => exact sum_at e v.ok z _
  | none =>
    have q : house d se s x=none := by
      cases w : house d se s x with
      | none => rfl
      | some a =>
        have p := label_iff.mp (u.ok.label w)
        have h := after.houses e v.separate p.1 (v:=x) (by rw [p.2];exact w)
        rw [z] at h;contradiction
    have m : project d se s o x=x := by rw [project,q];rfl
    rw [m,d.diag]
    have f : billAt d se t x 0 = fun _ => 0 := by funext a;simp [billAt]
    rw [f,all_zero]

def extra (d : Space V) (se : List (Ball V)) (s t : Stage V) (o : V) (p : Edge V) :=
  if sameCell d se t p.1 p.2 then 0 else
    d.d p.1 (project d se s o p.1)+d.d p.2 (project d se s o p.2)

theorem sum_extra (h : Pairing d pool se s t o) (p : Edge V) :
    sumOn (labelList se t) (repairBill d se s t o p) = extra d se s t o p := by
  unfold repairBill extra;split
  · exact all_zero _
  · rw [sumOn_add,sum_displacement h.data h.fine h.coarse h.after,
      sum_displacement h.data h.fine h.coarse h.after]

theorem outer_item (d : Space V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (p : Edge V) :
    sumOn (outerEdge d se s t o p) (fare d) ≤ outsideBill d se t p + extra d se s t o p := by
  simp only [outerEdge,outsideBill,extra];split
  · simp [sumOn];grind
  · have m := d.tri (project d se s o p.1) p.1 (project d se s o p.2)
    have n := d.tri p.1 p.2 (project d se s o p.2)
    have := d.symm (project d se s o p.1) p.1
    simp only [sumOn,List.foldr_cons,List.foldr_nil,fare];grind

theorem extra_limit (h : Geometry d pool o se s t K) (p : Edge V) (m : Within pool p) :
    extra d se s t o p ≤ 2*(2/(ratio-1))*outsideBill d se t p := by
  simp only [extra,outsideBill];split
  · grind
  · rename_i ne
    have u := h.displacement p.1 m.1 p.2 m.2 (Bool.eq_false_iff.mpr ne)
    have v := h.displacement p.2 m.2 p.1 m.1 ((same_exchange (x:=p.2)).trans (Bool.eq_false_iff.mpr ne))
    rw [d.symm p.2 p.1] at v;rw [fare];grind

end OnlineRTSP.Geo
