import Candidate.FrontTape
import Candidate.PriceInput
namespace OnlineRTSP.Bit
open Stack Network Advance Deterministic
variable {I J : Type} {N : I→Nat} {s : I→Expr} {V : I→Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {m : ∀ i, Dock (V i)} {r : ∀ i, V i→Rat} {L : Nat}
    {v w : ∀ i, V i} {B C time : I→Rat} {actor : I→Action} {g : Enclose.Book}

theorem ReadDock.board (h : ReadDock N s m r L) :
    Board N s (fun i => (m i).status) := by
  have q := h.launch
  unfold Clocked clockNumbers at q
  have x := q.fst
  have y := q.snd.fst
  have len := q.snd.snd.fst
  have old := q.snd.snd.snd.fst
  have base := q.snd.snd.snd.snd.snd.fst
  have work : Ready N s (fun i => (m i).launch.work) :=
    ((x.const (3/2:Rat)).ratSub q.snd.snd.snd.snd.fst).same
      (fun i => by dsimp only [Launch.L];grind)
  have pair := h.duration.1.ratAdd h.duration.2
  have ext := pair.ratSub x
  have omega0 := h.duration.2.ratAdd
    (h.duration.1.ratMin (h.duration.2.ratMin (len.ratDiv (x.const 2))))
  have free0 := h.delay.ratSub ext
  have penalty := ((x.const alpha).ratMul (((x.const 1).ratAdd x).ratAdd h.delay))
  have u : ∀ i,(m i).status=
      ⟨1,(m i).launch.x,(m i).launch.work,free (m i).launch (m i).offer (m i).delay,
      limit (m i).launch (m i).offer (m i).delay,spare (m i).launch (m i).offer,(m i).launch.y,
      (m i).launch.remain,buffer (m i).launch (m i).offer (m i).delay,(m i).launch.masses⟩ :=
    fun _ => record_exact ..
  simp only [u]
  exact ⟨x.const 1,x,work,(base.ratAdd free0).ratSub old,
    ((x.const 1).ratAdd penalty).ratAdd free0,(x.ratAdd ext).ratSub omega0,y,
    h.launch_prices.2,free0,h.launch_prices.1⟩

theorem ReadDock.partialRows (h : ReadDock N s m r L) :
    Children N s (fun i => (m i).halvesAt) := by
  refine ⟨fun k b => (h.bins.side k b).sumOn h.remainder,?_⟩
  intro k b
  exact (h.time.const (3/2:Rat)).ratMul ((h.bins.side k b).sumOn h.rates.1)

theorem Listed.choice_active {f : I→Point} (v : Values N s f) :
    Listed N s (fun i => Deterministic.active (f i)) :=
  ⟨⟨universe4,fun _ => all4 _⟩,fun p => v.four (fun k _ => p k) (fun k => (v k).const _)⟩

end OnlineRTSP.Bit

