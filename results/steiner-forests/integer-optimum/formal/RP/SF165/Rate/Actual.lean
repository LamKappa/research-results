import RP.SF165.Rate.Affine
import RP.SF165.Rate.Posterior

/-! Local action construction. All three promises, both response prices, the
timing choices and both plans use the same three price weights. -/
namespace R65.Rate
open Cfg
variable {m : W3} {k : Kind} {miss : Bool} {g : Signal}

theorem avg_eq_const (hm : m.Good) {f : Three ℚ} {x : ℚ} (he : ∀ i, f i = x) :
    m.avg f = x :=
  le_antisymm (m.avg_le hm fun i => (he i).le) (m.le_avg hm fun i => (he i).ge)

theorem bounds_avg {A : Three Body} (hm : m.Good)
    (h : ∀ i, (Action.mk g (A i)).bounds k miss) :
    (Action.mk g (Body.avg m A)).bounds k miss := by
  have e (i) := h i
  unfold Action.bounds at e
  simp only at e
  refine ⟨m.le_avg hm (fun i => (e i).1),m.avg_mono hm (fun i => (e i).2.1),
    m.avg_le hm (fun i => (e i).2.2.1),?_,?_,?_,?_⟩
  · exact fun hc => avg_eq_const hm fun i => (e i).2.2.2.1 hc
  · exact fun hc => avg_eq_const hm fun i => (e i).2.2.2.2.1 hc
  · exact fun hm' he => m.le_avg hm (fun i => (e i).2.2.2.2.2.1 hm' he)
  have u (i) := (e i).2.2.2.2.2.2
  exact ⟨m.le_avg hm (fun i => (u i).1),
    m.avg_le hm (fun i => (u i).2.1),
    m.le_avg hm (fun i => (u i).2.2.1),
    m.avg_le hm (fun i => (u i).2.2.2.1),
    m.le_avg hm (fun i => (u i).2.2.2.2.1),
    m.avg_le hm (fun i => (u i).2.2.2.2.2)⟩

theorem timed_avg {A : Three Body} (hm : m.Good) (h : ∀ i, timed k miss g (A i)) :
    timed k miss g (Body.avg m A) := by
  intro hf b hb
  have u (i) := h i hf b hb
  exact ⟨m.le_avg hm (fun i => (u i).1),
    m.avg_le hm (fun i => (u i).2.1),
    m.le_avg hm (fun i => (u i).2.2.1),
    m.avg_le hm (fun i => (u i).2.2.2.1),
    m.le_avg hm (fun i => (u i).2.2.2.2.1),
    m.avg_le hm (fun i => (u i).2.2.2.2.2.1),
    m.le_avg hm (fun i => (u i).2.2.2.2.2.2.1),
    m.avg_le hm (fun i => (u i).2.2.2.2.2.2.2)⟩

theorem votes_avg {A : Three (Index → Body)} (hm : m.Good) (h : ∀ i, Votes (A i)) :
    Votes (fun j => Body.avg m (fun i => A i j)) := by
  intro uv huv
  have h₁ := m.le_avg hm (f:=fun i =>
    voteAt uv.1 (A i (index uv.2.1 uv.2.2)) + voteAt uv.2 (A i (index uv.1.1 uv.1.2)))
    (x:=2*(-σ)) (fun i => h i uv huv)
  simpa only [voteAt,vote,Crossed,Body.avg,W3.avg_add,W3.avg_mul] using h₁

def Cell.answer (c : Cell) (k : Kind) (m : W3) (miss : Bool) (j : Index) :=
  Body.avg m (fun i => read k (c.price i) miss j)

variable {p : Patch} {c : Cell}

theorem Cell.side (h : c.OK k p) (i : Fin 3) (miss : Bool) :
    SideOK k (c.price i) miss := by
  cases miss
  · exact (h.2.1 i).2.1
  exact (h.2.1 i).2.2

theorem Cell.bounded (h : c.OK k p) (hm : m.Good) (miss : Bool) (j : Index) :
    (row miss (c.answer k m miss) j).bounds k miss :=
  bounds_avg (A := fun i => read k (c.price i) miss j) hm
    (fun i => ((Cell.side h i miss).2 j).2.1)

theorem Cell.voted (h : c.OK k p) (hm : m.Good) (miss : Bool) :
    Votes (c.answer k m miss) :=
  votes_avg (A:=fun i => read k (c.price i) miss) hm (fun i => (Cell.side h i miss).1)

theorem Cell.timing (h : c.OK k p) (hm : m.Good) (miss : Bool) (j : Index) :
    timed k miss (signal miss j) (c.answer k m miss j) :=
  timed_avg (A:=fun i => read k (c.price i) miss j) hm
    (fun i => ((Cell.side h i miss).2 j).2.2)

theorem read_permits (k : Kind) (B : Bank) (miss : Bool) (j : Index) (real : Bool) :
    Permits ((signal miss j).role k real) ((read k B miss j).plan real) := by
  unfold read Raw.read
  cases miss
  · exact blend_ok _ _
  · exact .atom (idle_ok _)

theorem Cell.plan (c : Cell) (k : Kind) (hm : m.Good) (miss : Bool) (j : Index) (real : Bool) :
    Permits ((signal miss j).role k real) ((c.answer k m miss j).plan real) :=
  Permits.combine (p:=fun i => (read k (c.price i) miss j).plan real) hm
    (fun i => read_permits k (c.price i) miss j real)

theorem idle_avg (hm : m.Good) :
    Plan.avg m (fun _ => idle) = idle := by
  simp only [Plan.avg,W3.avg_const hm]

theorem Cell.absent (c : Cell) (k : Kind) (hm : m.Good) (j : Index) (real : Bool) :
    (c.answer k m true j).plan real = idle := by
  simp only [Cell.answer,Body.avg,read,Raw.read,ite_true,idle_avg hm]

theorem Cell.money (h : c.OK k p) (hm : m.Good) (miss : Bool) (j : Index)
    {b : Bill} (hb : b ∈ bills k miss (signal miss j)) :
    -σ ≤ margin k (signal miss j) (Board.avg m (panels k p c.ignore))
      (c.answer k m miss j) b :=
  margin_polar (B:=panels k p c.ignore) (A:=fun i => read k (c.price i) miss j)
    hm (fun ij hi => h.2.2 ij hi miss j) hb

end R65.Rate
