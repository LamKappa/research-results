module

public import OFT.Area
public import OFT.Execute

/-! Integrate the actual service indicator and the job's residual
during that service, interval by interval, allowing preemption. -/
@[expose] public section

noncomputable section
namespace OFT
open MeasureTheory Set
open scoped Classical
variable {ι : Type} [Fintype ι] {I : Instance ι} {R : Rule ι}
  {s : State ι} {a : Option ι} {u : ℝ} {y : ι → ℝ → ℝ}

def working (I : Instance ι) (R : Rule ι) (y : ι → ℝ → ℝ) (i : ι) (v : ℝ) : ℝ :=
  if R (I.board (atTime y v)) = some i then 1 else 0

def servedWork (I : Instance ι) (R : Rule ι) (y : ι → ℝ → ℝ) (i : ι) (v : ℝ) :=
  working I R y i v * (I.p i - y i v)

def spent (p x : ℝ) := (p^2 - (p-x)^2)/2

structure Measured (I : Instance ι) (R : Rule ι) (s : State ι) (y : ι → ℝ → ℝ) : Prop where
  time : ∀ i, Area (working I R y i) 0 s.t (s.x i)
  work : ∀ i, Area (servedWork I R y i) 0 s.t (spent (I.p i) (s.x i))

theorem measured_start (I : Instance ι) (R : Rule ι) :
    Measured I R (State.initial ι) (fun _ _ => 0) :=
  ⟨fun _ => Area.refl ..,fun i => by simp [State.initial,spent,Area]⟩

theorem History.interval (h : History I R s y) (e : I.Step s a u)
    (hr : R (I.board s) = a) (hs : Stable I R) {t : ℝ} (ht : t ∈ Ico s.t u) :
    R (I.board (atTime (s.extend a u y) t)) = a := by
  rw [State.at_during h a ht.1 ht.2.le]
  rcases ht.1.eq_or_lt with rfl|hl
  · rwa [State.next_here]
  · exact hs e hr hl ht.2

theorem Measured.more (m : Measured I R s y) (h : History I R s y) (e : I.Step s a u)
    (hr : R (I.board s) = a) (hs : Stable I R) :
    Measured I R (s.next a u) (s.extend a u y) := by
  let z := s.extend a u y
  have past (i : ι) (t : ℝ) (ht : t ∈ Ico 0 s.t) :
      working I R y i t = working I R z i t := by
    simp only [working,z,State.at_past e.lt.le a ht.2.le]
  have past' (i : ι) (t : ℝ) (ht : t ∈ Ico 0 s.t) :
      servedWork I R y i t = servedWork I R z i t := by
    rw [servedWork,servedWork,past i t ht]
    rw [show z i t = y i t from State.past e.lt.le _ ht.2.le _]
  have hw (i : ι) (t : ℝ) (ht : t ∈ Ico s.t u) :
      working I R z i t = if a = some i then 1 else 0 := by
    unfold working z;rw [h.interval e hr hs ht]
  constructor
  · intro i
    have he : Area (working I R z i) s.t u (inc a (u-s.t) i) := by
      have hh := (Area.constant e.lt.le (if a = some i then 1 else 0)).congr
        (g:=working I R z i) (fun t ht => (hw _ t ht).symm)
      rw [show inc a (u-s.t) i = (u-s.t)*(if a = some i then 1 else 0) by
        unfold inc;split <;> ring]
      exact hh
    exact ((m.time i).congr (fun t ht => past i t ht)).join he e.ok.tn e.lt.le
  · intro i
    have he : Area (servedWork I R z i) s.t u
        (spent (I.p i) ((s.next a u).x i) - spent (I.p i) (s.x i)) := by
      by_cases hi : a = some i
      · have hh := Area.decline e.lt.le (I.p i) (s.x i)
        simp only [State.next,inc_hit hi,spent]
        convert hh.congr (g:=servedWork I R z i) (fun t ht => ?_) using 1
        · ring
        · rw [servedWork,hw _ _ ht,ite_eq_left hi,one_mul]
          unfold z;rw [State.during h a ht.1 ht.2.le,inc_hit hi]
      · simp only [State.next,inc_miss hi,add_zero,sub_self]
        have hh := (Area.constant e.lt.le 0).congr (g:=servedWork I R z i) (fun t ht => by
          rw [servedWork,hw _ _ ht,ite_eq_right hi,zero_mul])
        simpa only [mul_zero] using hh
    have hh := ((m.work i).congr (fun t ht => past' i t ht)).join he e.ok.tn e.lt.le
    rw [add_sub_cancel] at hh
    exact hh

end OFT
