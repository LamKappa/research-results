import Candidate.OnRecord
namespace OnlineRTSP.Bit
open Stack
variable {k : Nat}

def flatPose (p : Pose k) := (p.now,tagSite p.site)
def atEnd (d : Data k) (l : Log k) := arrive d (start k) (realize l)

theorem pose_step (d : Data k) (l : Log k) (e : Record (Act k)) :
    atEnd d (l++[e]) = arrive d (atEnd d l) (realize [e]) := by
  rw [atEnd,realize_append,arrive_append];rfl

theorem pose_width (d : Data k) (r : Calendar k) (l : Log k) :
    width (flatPose (atEnd d l)) ≤ 8*width (entries l)+8*capacity d r+4*k+21 := by
  have b := (size_short l).close (dimension d r)
  change OnlineRTSP.width (atEnd d l).now ≤ _ at b
  have := (rwidth (atEnd d l).now).2
  have := width_location (atEnd d l).site
  rw [flatPose,width_pair]
  omega

variable {I : Type} {n m : I → Nat} {s : I → Expr} {d : ∀ i, Data (m i)}
    {r : ∀ i, Calendar (m i)} {w : ∀ i, Log (m i)}

theorem Access.pose (h : Access n s m d r) (code : Script n s w) :
    Ready n s (fun i => flatPose (atEnd (d i) (w i))) := by
  let F := fun i (l : Log (m i)) => flatPose (atEnd (d i) l)
  have size : Bounded (fun j : Visit w => n j.i) (fun j => width (j.prefixValue F)) := by
    let bound := ((((Bounded.const n 8).times code.values.bound).plus
      ((Bounded.const n 8).times h.cap)).plus ((Bounded.const n 4).times h.dim.bound)).plus
      (Bounded.const n 21)
    apply (bound.reindex Visit.i).le
    intro j
    apply Nat.le_trans (pose_width (d j.i) (r j.i) j.prev)
    have t : width (entries j.prev) ≤ width (entries (w j.i)) := j.widthPrev (fun _ => flatAction)
    omega
  apply code.list.scan F (code.values.const ((0:Rat),(0:Nat))) size
  intro z act old ctx
  have a : Ready _ z (fun j => flatAction j.a) := act
  have p : Ready _ z (fun j => tagSite (atEnd (d j.i) j.prev).site) := old.snd
  have e := h.pull Visit.i ctx
  change Ready _ z (fun j => F j.i (j.prev++[j.a]))
  apply a.action (fun j item => F j.i (j.prev++[item]))
  · intro J z' g x q t y
    have dist := (e.pull g q).price (p.pull g q) y
    apply ((t.ratAdd dist).pair y).same
    intro j
    simp only [F,pose_step,realize,arrive_cons,next];rfl
  · intro J z' g x q t y
    have serv := (e.pull g q).service y
    apply ((t.ratAdd serv).pair (p.pull g q)).same
    intro j
    simp only [F,pose_step,realize,arrive_cons,next];rfl

theorem Access.makespan (h : Access n s m d r) (code : Script n s w) :
    Ready n s (fun i => OnlineRTSP.makespan (d i) (w i)) := (h.pose code).fst

end OnlineRTSP.Bit
