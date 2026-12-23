import Poster

namespace UnknownLocations.Cost
open OnlineRTSP.Stack OnlineRTSP.Bit
open OnlineRTSP (Machine Poly)
variable {ρ : Rat} {f : Solver} {A B : List Job}

theorem rows_prefix {a b : List Job} (h : Rows n (a ++ b)) : Rows n a := by
  induction a generalizing n with
  | nil => exact .nil
  | cons x a ih =>
    rw [List.cons_append] at h
    cases h with
    | push eq sz rest => exact .push eq sz (ih rest)

theorem calendar_prefix (m : Calendar (A ++ B)) : Calendar A := by
  have sub : (depot :: A).Sublist (depot :: (A ++ B)) :=
    (List.sublist_append_left A B).cons_cons _
  exact ⟨rows_prefix m.rows,m.ordered.sublist (List.sublist_append_left ..),
    fun _ h => m.origin _ (List.mem_append_left _ h),
    fun _ a _ b => m.valid _ (sub.subset a) _ (sub.subset b),
    fun _ a _ b _ c => m.tri _ (sub.subset a) _ (sub.subset b) _ (sub.subset c)⟩

theorem frame {X Y : Type} [Codec X] [Codec Y] (a : X) (x : Y) :
    bytes (a,x) = true :: bytes a ++ bytes x := rfl

-- The event device stores the old rows, accepts one new row, and replaces
-- the schedule for the silent continuation. At a common timestamp all
-- packets precede dispatch. We charge the input, output, and machine steps
-- at each invocation, with additional linear allowance for copying frames.
def fee (i k o : Nat) := 1+4*i+k+4*o

inductive Conversation (vm : Machine) (ρ : Rat) (f : Solver) :
    List Job → List Panel → Nat → Prop where
  | nil : Conversation vm ρ f [] [] 1
  | update {a : List Job} {x : Job} {last : List Panel} {c k : Nat} :
    Conversation vm ρ f a last c →
    vm.Sends (bytes (a,x)) k (bytes (reply ρ f (a++[x]))) →
    Conversation vm ρ f (a++[x]) (reply ρ f (a++[x])).2
      (c + fee (bytes (a,x)).length k (bytes (reply ρ f (a++[x]))).length)

def localBound (q : Poly) := 1 + 4*Poly.var + 5*q

theorem frame_size (a : List Job) (x : Job) : width (a,x) = width (a++[x]) := by
  have h := width_append a [x]
  rw [width_pair]
  rw [width_cons,width_nil] at h
  omega

theorem accumulate (p : 1 ≤ ρ) (ok : Plain ρ f) (pt : StaticProgram f) :
    ∃ (vm : Machine) (poly : Poly), ∀ A : List Job, Calendar A →
      ∃ c, Conversation vm ρ f A (reply ρ f A).2 c ∧ c ≤ poly.atN (width A) := by
  obtain ⟨vm,q,solve⟩ := one_update p ok pt
  have all (A : List Job) (m : Calendar A) :
      ∃ c, Conversation vm ρ f A (reply ρ f A).2 c ∧
        c ≤ 1+A.length*(localBound q).atN (width A) := by
    induction A using byEnd with
    | nil => exact ⟨1,.nil,by simp⟩
    | push a x ih =>
      obtain ⟨c,before,old⟩ := ih (calendar_prefix m)
      obtain ⟨k,hk,bd⟩ := solve a x m
      refine ⟨_,.update before hk,?_⟩
      have out := hk.writes
      have small : fee (bytes (a,x)).length k (bytes (reply ρ f (a++[x]))).length ≤
          (localBound q).atN (width (a++[x])) := by
        rw [←frame_size]
        change 1+4*width (a,x)+k+4*(bytes _).length ≤
          1+4*width (a,x)+5*q.atN (width (a,x))
        omega
      have wide : width a ≤ width (a++[x]) := sub_width (List.sublist_append_left ..)
      have bigger := Nat.mul_le_mul_left a.length ((localBound q).mono wide)
      rw [List.length_append,List.length_singleton,Nat.succ_mul]
      omega
  refine ⟨vm,1+Poly.var*localBound q,?_⟩
  intro a m
  obtain ⟨c,h,b⟩ := all a m
  refine ⟨c,h,Nat.le_trans b (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (Nat.le_of_succ_le (width_length _))) _)⟩

def dispatch (t : Rat) (l : List Panel) :=
  l.filter (fun a => decide (a.1.start ≤ t))

theorem dispatch_eq (t : Rat) (l : List Trip) :
    dispatch t (script l) = script (visible t l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [dispatch,script,visible,List.map_cons,List.filter_cons,post] at *
    split <;> simp [ih] <;> rfl

theorem stable (ρ : Rat) (f : Solver) (A B : List Job) (t : Rat)
    (h : ∀ x ∈ B, t < x.time) :
    dispatch t (reply ρ f (A ++ B)).2 = dispatch t (reply ρ f A).2 := by
  unfold reply strategy
  simp only [dispatch_eq,causal A B h]

theorem reveal_all (A : List Job) (ρ : Rat) (f : Solver) :
    ((reply ρ f A).2.map Prod.fst = (policy ρ f A).quiet.log) ∧
    ((reply ρ f A).2.flatMap (fun a => a.2.1) = records (policy ρ f A).quiet.log) := by
  unfold policy
  rw [cached]
  exact script_eq _

theorem exec_conversation (p : 1 ≤ ρ) (ok : Plain ρ f) (pt : StaticProgram f) :
    ∃ (vm : Machine) (poly : Poly), ∀ A : List Job, Calendar A →
      let sol := policy ρ f A
      (∃ c, Conversation vm ρ f A (script sol.quiet.log) c ∧ c ≤ poly.atN (width A)) ∧
      Executed sol.quiet.log sol.quiet.home ∧
      ((records sol.quiet.log).map UnknownLocations.Visit.job).Perm A ∧
      sol.quiet.home ≤ (1+ρ)*OPT A ∧
      (∀ B t, (∀ x ∈ B, t < x.time) →
        dispatch t (reply ρ f (A++B)).2 = dispatch t (reply ρ f A).2) := by
  obtain ⟨vm,q,all⟩ := accumulate p ok pt
  refine ⟨vm,q,?_⟩
  intro a m
  obtain ⟨feas,perm,_,cost,_⟩ := online_transfer p ok m
  refine ⟨?_,feas,perm,cost,fun b t h => stable ρ f a b t h⟩
  unfold policy
  rw [cached]
  exact all a m

theorem online_bit_five_halves :
    ∃ (vm : Machine) (poly : Poly), ∀ A : List Job, Calendar A →
      let sol := unknownTSP A
      (∃ c, Conversation vm (3/2) Static.solve A (script sol.quiet.log) c ∧
        c ≤ poly.atN (width A)) ∧
      Executed sol.quiet.log sol.quiet.home ∧
      ((records sol.quiet.log).map UnknownLocations.Visit.job).Perm A ∧
      2*sol.quiet.home ≤ 5*OPT A ∧
      (∀ B t, (∀ x ∈ B, t < x.time) →
        dispatch t (reply (3/2) Static.solve (A++B)).2 = dispatch t (reply (3/2) Static.solve A).2) := by
  obtain ⟨vm,q,go⟩ := exec_conversation (by grind) Static.plain baseline_program
  exact ⟨vm,q,fun a m => by
    obtain ⟨c,e,p,b,h⟩ := go a m
    exact ⟨c,e,p,by unfold unknownTSP; grind,h⟩⟩
#print axioms accumulate
#print axioms exec_conversation
#print axioms online_bit_five_halves
end UnknownLocations.Cost
