import Candidate.SplitRun
namespace OnlineRTSP.Route
variable {V : Type} {c d : V → Bool} {u v w t : Series V} {e : List (Arc V)}

def countCross (c : V → Bool) (w : Series V) := ((roads w).filter (crosses c)).length
def onMark (c : V → Bool) (m : Mark V) := c m.2
def inArc (c : V → Bool) (a : Arc V) := c a.2.1 && c a.2.2

structure Restricts (c : V → Bool) (w u : Series V) : Prop where
  pos : ((placements w).filter (onMark c)).Perm (placements u)
  road : ((roads w).filter (inArc c)).Perm (roads u)

theorem OnSide.arc {b : Bool} (h : OnSide c b u) {a} (m : a ∈ roads u) :
    c a.2.1=b ∧ c a.2.2=b :=
  ⟨h.mark (arc_marks m).1,h.mark (arc_marks m).2⟩

theorem Division.first (h : Division c w u v e) : Restricts c w u := by
  constructor
  · have z := h.order.items.filter (onMark c)
    have l : (placements u).filter (onMark c)=placements u := List.filter_eq_self.mpr (fun _ m => h.left.mark m)
    have r : (placements v).filter (onMark c)=[] :=
      List.filter_eq_nil_iff.mpr (fun _ m => by rw [onMark,h.right.mark m];decide)
    rw [List.filter_append,l,r,List.append_nil] at z
    exact z
  · have z := h.order.edges.filter (inArc c)
    have mixed : e.filter (inArc c)=[] := by
      apply List.filter_eq_nil_iff.mpr;intro a m
      have r := h.mixed _ m
      unfold crosses at r;unfold inArc;grind
    have used : (roads u).filter (inArc c)=roads u := List.filter_eq_self.mpr
      (fun _ m => Bool.and_eq_true_iff.mpr (h.left.arc m))
    have outside : (roads v).filter (inArc c)=[] := by
      apply List.filter_eq_nil_iff.mpr;intro a m
      rw [inArc,(h.right.arc m).1];simp
    rw [List.filter_append,List.filter_append,mixed,used,outside,List.nil_append,List.append_nil] at z
    exact z

theorem Division.second (h : Division c w u v e) : Restricts (fun x => !(c x)) w v := by
  have r : Division (fun x => !(c x)) w v u e := by
    refine ⟨h.order.swap,?_,?_,?_⟩
    · intro p m x t;dsimp only;rw [h.right p m x t];rfl
    · intro p m x t;dsimp only;rw [h.left p m x t];rfl
    · intro a m;have q := h.mixed a m
      simp [crosses] at q ⊢;exact q
  exact r.first

theorem Division.cut (h : Division c w u v e) :
    ((roads w).filter (crosses c)).Perm e := by
  have z := h.order.edges.filter (crosses c)
  have used : e.filter (crosses c)=e := List.filter_eq_self.mpr h.mixed
  have pure {q : Series V} {b} (p : OnSide c b q) : (roads q).filter (crosses c)=[] := by
    apply List.filter_eq_nil_iff.mpr;intro a m
    rw [crosses,(p.arc m).1,(p.arc m).2];simp
  rw [List.filter_append,List.filter_append,used,pure h.left,pure h.right,List.nil_append,List.append_nil] at z
  exact z

theorem Division.pieces (h : Division c w u v e) :
    u.length+v.length=w.length+countCross c w := by
  rw [countCross,h.cut.length_eq];exact h.order.size

theorem Restricts.rank (h : Restricts c w u) : u.length ≤ w.length+countCross c w := by
  obtain ⟨a,b,f,g⟩ := divide c w
  have x := h.pos.symm.trans g.first.pos
  have y := h.road.symm.trans g.first.road
  have := count u;have := count a;have := x.length_eq;have := y.length_eq;have := g.pieces;omega

theorem Restricts.fewer (h : Restricts c w u) (d : V → Bool) : countCross d u ≤ countCross d w := by
  unfold countCross
  rw [←(h.road.filter (crosses d)).length_eq]
  exact (List.filter_sublist.filter _).length_le

theorem Restricts.trans (h : Restricts c w u) (j : Restricts d u t)
    (subset : ∀ x, d x=true → c x=true) : Restricts d w t := by
  constructor
  · have p := h.pos.filter (onMark d)
    rw [List.filter_filter,show (fun x => onMark d x && onMark c x)=onMark d by
      funext x;unfold onMark;apply Bool.eq_iff_iff.mpr;simp only [Bool.and_eq_true];have := subset x.2;grind] at p
    exact p.trans j.pos
  · have p := h.road.filter (inArc d)
    rw [List.filter_filter,show (fun x => inArc d x && inArc c x)=inArc d by
      funext x;unfold inArc;have := subset x.2.1;have := subset x.2.2;grind] at p
    exact p.trans j.road

theorem Restricts.identity (w : Series V) : Restricts (fun _ => true) w w := by
  constructor <;> rw [List.filter_eq_self.mpr (by intro;intro;rfl)]

theorem Restricts.size (h : Restricts c w u) : (placements u).length ≤ (placements w).length := by
  rw [←h.pos.length_eq];exact List.length_filter_le ..

end OnlineRTSP.Route
