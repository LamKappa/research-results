import Candidate.GeometryPrice
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}
variable {x y o : V} {K : Rat} {l : List V}

variable {g : Graph V} {whole march targets line : List V}

theorem repair_positive (d : Space V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (p : Edge V) (a : Ball V) :
    0 ≤ repairBill d se s t o p a := by
  have := d.pos p.1 (project d se s o p.1)
  have := d.pos p.2 (project d se s o p.2)
  unfold repairBill displacement billAt;split <;> grind

theorem internal_positive (d : Space V) (se : List (Ball V)) (t : Stage V)
    (p : Edge V) (a : Ball V) :
    0 ≤ internalBill d se t p a := by
  unfold internalBill billAt insideBill fare
  have := d.pos p.1 p.2
  split <;> grind

theorem link_positive (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (a : Ball V) :
    0 ≤ linkPrice d pool se s t o a := nn_sum (fun _ _ => d.pos ..)

theorem margin_positive (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (g : Graph V) (x : V) (a : Ball V) :
    0 ≤ rent d se t o x a+allowance d pool se s t o g a := by
  have z := link_positive d pool se s t o a
  have q : 0 ≤ crossFees d se s t o g a := nn_sum (fun _ _ => repair_positive ..)
  have w : 0 ≤ rent d se t o x a := d.pos ..
  unfold allowance;grind

theorem bill_le (a : Ball V) (sub : g.Sublist (moves o whole)) :
    crossFees d se s t o g a ≤ crossFees d se s t o (moves o whole) a :=
  sub_cost _ (fun _ => repair_positive ..) sub

def Due (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (x : V) (g : Graph V) (work : Ball V → Rat) :=
  ∀ a ∈ labelList se t, work a ≤ areaI d se t g a + rent d se t o x a +
    allowance d pool se s t o g a

theorem actual_work {work : Ball V → Rat}
    (h : ∀ a ∈ labelList se t, work a ≤ areaI d se t g a) :
    Due d pool se s t o x g work := by
  intro a m
  have := margin_positive d pool se s t o g x a
  have := h a m;grind

def Tracks (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o x : V) (l : List V) (a : Ball V) (v : List V) :=
  v.Nodup ∧ center d se t o a ∈ v ∧
    ∀ y ∈ v, y=center d se t o a ∨ y ∈ cell d pool se t a ∧ y ∈ x::l

theorem Geometry.prices_due (h : Geometry d pool o se s t K)
    (all : ∀ v, v ∈ pool) (last : endpoint x l=o)
    {W : Ball V → List V} (keep : ∀ a ∈ labelList se t, Tracks d pool se t o x l a (W a)) :
    Due d pool se s t o x (moves x l) (fun a => Price.mu pool (W a) d) := by
  intro a m
  obtain ⟨nd,root,p⟩ := keep a m
  have u := h.inner_price all nd (all _) (fun _ _ => all _) last root p
  rw [internal_identity] at u;unfold allowance;grind

theorem Geometry.individual (h : Geometry d pool o se s t K)
    (all : ∀ v, v ∈ pool) (last : endpoint x l=o)
    (sub : (moves x l).Sublist (moves o whole))
    (keep : Tracks d pool se t o x l a targets) :
    Price.mu pool targets d ≤ areaI d se t (moves x l) a +
      (allowance d pool se s t o (moves o whole) a+2*Geo.diameter d (cell d pool se t a)) := by
  have u := h.inner_price all keep.1 (all _) (fun _ _ => all _) last keep.2.1 keep.2.2
  rw [internal_identity] at u
  have r := h.rent (all x) a
  have p := diameter_nonneg d (cell d pool se t a)
  have := bill_le (d:=d) (se:=se) (s:=s) (t:=t) a sub
  unfold allowance;grind

theorem Geometry.sum_due (h : Geometry d pool o se s t K) (mx : x ∈ pool)
    {work : Ball V → Rat} (due : Due d pool se s t o x g work) :
    sumOn (labelList se t) work + areaX d se t g ≤
      sumOn g (fare d) + diamSum d pool se t + Geo.crossing d se s t o g + 2*linkSum d pool se s t o := by
  have u := sumOn_mono _ due
  rw [sumOn_add,sumOn_add,sum_cap h.assembly] at u
  have w : sumOn (labelList se t) (Geo.rent d se t o x) ≤ diamSum d pool se t :=
    sumOn_mono _ (fun _ _ => h.rent mx _)
  have y := inside_sum h.assembly.coarse h.assembly.data g
  grind
end OnlineRTSP.Geo
