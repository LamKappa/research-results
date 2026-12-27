import Candidate.Offline2087.InputCost

/-! Pay for the whole calculation of the timetable and for serialization. -/
namespace Offline2087
open OnlineRTSP OnlineRTSP.Stack OnlineRTSP.Bit

namespace Print
variable {n : Nat}
abbrev State (n : Nat) := Site n × Rat × List Row
def blank (n : Nat) : State n := (none,0,[])
def startAt (d : Data n) (r : Calendar n) (p : State n) (v : Fin n) :=
  max (p.2.1 + d.dist p.1 (some v)) (r v)
def advance (d : Data n) (r : Calendar n) (p : State n) (v : Fin n) : State n :=
  let t := startAt d r p v
  (some v, t + d.work v, p.2.2 ++ [(t,v.val+1)])
def shown (p : State n) := (tagSite p.1,p.2)
def run (d : Data n) (r : Calendar n) (l : List (Fin n)) :=
  l.foldl (advance d r) (blank n)
def done (d : Data n) (p : State n) :=
  p.2.2 ++ [(p.2.1+d.dist p.1 none,0)]

theorem steps (d : Data n) (r : Calendar n) (l : List (Fin n)) (p : State n) :
    done d (l.foldl (advance d r) p) = p.2.2 ++ schedule d r p.1 p.2.1 l := by
  induction l generalizing p with
  | nil => rfl
  | cons v l ih =>
    rw [List.foldl_cons,ih]
    simp only [advance,startAt,schedule,List.append_assoc,List.singleton_append]

theorem printed (d : Data n) (r : Calendar n) (l : List (Fin n)) :
    done d (run d r l) = schedule d r none 0 l :=
  steps d r l (blank n)

def limit (b k : Nat) := 1 + k*(2*b+2)
def allowance (b k : Nat) :=
  4*b+5 + (8*limit b k+7 + ((8*limit b k+4*b+14)*k+1)+1)+1

theorem reverseRec {A : Type} {motive : List A → Prop}
    (l : List A) (nil : motive [])
    (snoc : ∀ l v, motive l → motive (l ++ [v])) : motive l := by
  rw [← List.reverse_reverse l]
  generalize l.reverse = t
  induction t with
  | nil => exact nil
  | cons a l ih => rw [List.reverse_cons];exact snoc _ _ ih

theorem bound (d : Data n) (r : Calendar n) {b : Nat} (h : Controlled d r b)
    (l : List (Fin n)) :
    let p := run d r l
    p.2.2.length = l.length ∧ OnlineRTSP.width p.2.1 ≤ limit b l.length ∧
    ∀ x ∈ p.2.2, Bit.width x ≤ 8*limit b l.length + 4*b + 13 := by
  induction l using reverseRec with
  | nil =>
    have he : OnlineRTSP.width 0 = 1 := by decide +kernel
    simp only [run,blank,List.foldl_nil,List.length_nil,he,limit,Nat.zero_mul]
    simp
  | snoc l v ih =>
    let p := run d r l
    let t := startAt d r p v
    obtain ⟨len,cap,low⟩ := ih
    have a := h.arc p.1 (some v)
    have b₁ := h.service v
    have c := h.release v
    have x := width_add p.2.1 (d.dist p.1 (some v))
    have y := width_max (p.2.1+d.dist p.1 (some v)) (r v)
    have z := width_add t (d.work v)
    have e : limit b (l.length+1) = limit b l.length + (2*b+2) := by
      rw [limit,limit,Nat.succ_mul,Nat.add_assoc]
    have u : OnlineRTSP.width t ≤ limit b (l.length+1) ∧
        OnlineRTSP.width (t+d.work v) ≤ limit b (l.length+1) := by
      change OnlineRTSP.width p.2.1 ≤ _ at cap
      change OnlineRTSP.width t ≤ _ at y
      omega
    have step : run d r (l++[v]) = advance d r p v := by
      rw [run,List.foldl_append];rfl
    simp only [step,advance,List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
    refine ⟨by rw [len],u.2,?_⟩
    intro x hx
    rcases List.mem_append.mp hx with h₁|h₁
    · have := low x h₁
      omega
    · obtain rfl := List.mem_singleton.mp h₁
      rw [width_pair]
      have h₁ := (rwidth t).2
      have h₂ := width_small (v.val+1)
      have h₃ := h.dim
      change Bit.width t + _ + _ ≤ _
      omega

theorem size (d : Data n) (r : Calendar n) {b : Nat} (h : Controlled d r b)
    (l : List (Fin n)) {k : Nat} (hk : l.length ≤ k) :
    Bit.width (shown (run d r l)) ≤ allowance b k := by
  obtain ⟨cnt,clk,rr⟩ := bound d r h l
  have z : limit b l.length ≤ limit b k :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _
  have a : Bit.width (run d r l).2.2 ≤ (8*limit b k+4*b+14)*k+1 := by
    have e := width_list rr
    rw [cnt] at e
    apply Nat.le_trans e
    exact Nat.add_le_add (Nat.mul_le_mul (by omega) hk) (Nat.le_refl _)
  have e := h.dim
  have l₀ := (rwidth (run d r l).2.1).2
  have t := width_location (run d r l).1
  unfold shown allowance
  rw [width_pair,width_pair]
  change Bit.width (tagSite (run d r l).1) +
    (Bit.width (run d r l).2.1+Bit.width (run d r l).2.2+1)+1 ≤ _
  omega

variable {I : Type} {N m : I → Nat} {X : I → Expr}
  {d : ∀ i, Data (m i)} {r : ∀ i, Calendar (m i)}

theorem allowance_poly {a k : I → Nat} (h : Bounded N a) (g : Bounded N k) :
    Bounded N (fun i => allowance (a i) (k i)) := by
  have b := (Bounded.const N 4).times h
  have z := (Bounded.const N 1).plus
    (g.times (((Bounded.const N 2).times h).plus (Bounded.const N 2)))
  have q := (Bounded.const N 8).times z
  have u := (((q.plus b).plus (Bounded.const N 14)).times g).plus (Bounded.const N 1)
  exact (((b.plus (Bounded.const N 5)).plus
      (((q.plus (Bounded.const N 7)).plus u).plus (Bounded.const N 1))).plus (Bounded.const N 1))

theorem scan (input : Access N X m d r) {l : ∀ i, List (Fin (m i))} (h : Calc N X l) :
    Ready N X (fun i => shown (run (d i) (r i) (l i))) := by
  have raw : Display N X l (fun _ => Fin.val) :=
    h.asDisplay.transform (fun _ => Fin.val) (fun p _ => p)
  let F := fun i v => shown (run (d i) (r i) v)
  have cap : Bounded (fun j : Visit l => N j.i)
      (fun j => Bit.width (j.prefixValue F)) := by
    apply ((allowance_poly input.cap raw.num.bound).reindex Visit.i).le
    intro j
    exact size _ _ (dimension _ _) _ j.steps
  refine raw.scan F (input.dist.const (0,(0:Rat),([] : List Row))) cap ?_
  · intro z p old ctx
    have a := input.pull Visit.i ctx
    let x := fun j : Visit l => (run (d j.i) (r j.i) j.prev).1
    have step := (old.snd.fst.ratAdd
      (a.price (x:=x) (y:=fun j => some j.a) old.fst p.toSite)).ratMax (a.date (x:=fun j => j.a) p)
    have work := step.ratAdd (a.service (x:=fun j => j.a) p)
    have item := step.pair (p.add (p.const 1))
    have rows := old.snd.snd.append (item.cons (item.nil _))
    apply (p.toSite.pair (work.pair rows)).same
    intro j
    simp only [Visit.extension,F,run,List.foldl_append,List.foldl_cons,List.foldl_nil];rfl

theorem schedule_code (input : Access N X m d r)
    {l : ∀ i, List (Fin (m i))} (h : Calc N X l) :
    Ready N X (fun i => schedule (d i) (r i) none 0 (l i)) := by
  have z := scan input h
  have f := z.snd.fst.ratAdd (input.price
    (x:=fun i => (run (d i) (r i) (l i)).1) (y:=fun _ => none) z.fst (z.const 0))
  have t := f.pair (z.const (0:Nat))
  exact (z.snd.snd.append (t.cons (t.nil _))).same (fun i => printed ..)

end Print

theorem implement {f : Algorithm} (h : Fast f) : Implements f :=
  PT.compiled (input:=Case.payload) (n:=Case.total) (output:=tapeOut f)
    (Print.schedule_code input_fields h).writePlan

theorem backup_machine : Implements backup := implement backup_fast

theorem certify {f : Algorithm} (h : Fast f) (ok : ∀ i, Good i.inp (result f i)) :
    Certifies f := (certificate_iff f).mpr ⟨implement h,ok⟩

end Offline2087
