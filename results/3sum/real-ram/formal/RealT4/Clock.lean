import RealT4.Simulation
import RealT4.Loader

/-! The RAM clock is read off a derivation. Uniqueness is independent of
any proposed budget or output. No clock takes part in control flow. -/
noncomputable section
namespace RealT4.Ram
open Machine Machine.Phys

variable {M p i t d : ℕ} {H J : Heap} {task : Task}

/-- The magnitude parameter is only a check. Changing it cannot change
the result, cost or stack of a successful run. -/
theorem Steps.unique (r : Steps M task H p J i t d) :
    ∀ {N K j u e}, Steps N task H p K j u e → J = K ∧ i = j ∧ t = u ∧ d = e := by
  induction r <;> intro N K j u e h <;> cases h <;> grind

/- A logical projection of the actual step count. The default is
irrelevant on any configuration admitting a finite execution. -/
open Classical in
def clock (a : Block) (H : Heap) (p : ℕ) : ℕ :=
  if h : ∃ t M J q d, Steps M (.go a) H p J q t d then h.choose else 0

theorem Steps.clock_eq {a : Block} (r : Steps M (.go a) H p J i t d) : clock a H p = t := by
  rw [clock,dite_eq_left (show ∃ t M J q d, Steps M (.go a) H p J q t d from ⟨_,_,_,_,_,r⟩)]
  exact (Exists.choose_spec (show ∃ t M J q d, Steps M (.go a) H p J q t d from
    ⟨_,_,_,_,_,r⟩)).elim fun _ h => h.elim fun _ h => h.elim fun _ h =>
      h.elim fun _ s => (s.unique r).2.2.1

theorem load_addr (d : Data) (H : Heap) : (load H d).ptr < (load H d).heap.next := by
  cases d <;> exact Nat.lt_succ_self _

def cpu (a : Block) (o : Out) := clock a o.heap o.ptr

def Core (M : ℕ) (a : Block) (o v : Out) (t : ℕ) :=
  Fits M o.heap ∧ o.ptr < o.heap.next ∧ Fits M v.heap ∧ v.ptr < v.heap.next ∧
  ∃ d, Steps M (.go a) o.heap o.ptr v.heap v.ptr t d ∧ 6*d ≤ t

theorem core [Fmt X] [Fmt Y] (f : Code X Y) (o : Out) (h : o.ptr < o.heap.next)
    (z : Fits M (execute f o.heap o.ptr).heap) :
    Core M (compile f) o (pay o.cost (execute f o.heap o.ptr)) (cpu (compile f) o) ∧
    cpu (compile f) o ≤ 512 * (execute f o.heap o.ptr).cost := by
  have a := compiled f o.heap o.ptr
  obtain ⟨i,t,d,r,l⟩ := a.use h z
  rw [cpu,r.clock_eq]
  exact ⟨⟨z.prev a.grow,h,z,i,d,r,r.stack⟩,l⟩

def duration (a : Block) (d : Data) :=
  Ports.loadTime d + cpu a (load Heap.empty d)

/-- The ordinary input and empty heap determine both the execution and
the time. The intermediate heap below is the heap produced by the loader. -/
def Invoke (M : ℕ) (a : Block) (d : Data) (v : Out) (t : ℕ) :=
  ∃ o l k, Ports.Load M d o l ∧ Core M a o v k ∧ t = l+k

theorem invoke [Fmt X] [Fmt Y] (f : Code X Y) (x : X) (z : Fits M (start f x).heap) :
    Invoke M (compile f) (pack x) (start f x) (duration (compile f) (pack x)) ∧
    duration (compile f) (pack x) ≤ 512 * (start f x).cost := by
  let o := load Heap.empty (pack x)
  obtain ⟨c,h⟩ := core f o (load_addr _ _) z
  obtain ⟨u,v⟩ := Ports.load_ok (pack x) c.1.sound c.1.size
  refine ⟨⟨o,_,_,u,c,rfl⟩,?_⟩
  rw [duration,start,pay,Nat.mul_add]
  exact Nat.add_le_add v h


theorem input_paid (a : Block) (d : Data) : d.cells ≤ duration a d :=
  (Ports.load_lower d).trans (Nat.le_add_right _ _)

end RealT4.Ram
