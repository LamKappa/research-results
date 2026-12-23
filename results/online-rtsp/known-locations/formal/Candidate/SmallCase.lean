import Candidate.ByTable
namespace OnlineRTSP.Bit
open Stack 
variable {I J A B : Type} {N : I → Nat} {s y : I → Expr} {x : I → A} {k : I → Bool}

variable {z : I→B}

theorem Listed.pair (v : Listed N s x) (u : Listed N s z) :
    Listed N s (fun i => (x i,z i)) := by
  obtain ⟨l,t⟩ := v.hit
  obtain ⟨r,w⟩ := u.hit
  refine ⟨⟨l.flatMap (fun a => r.map (Prod.mk a)),?_⟩,?_⟩
  · exact fun i => List.mem_flatMap.mpr ⟨x i,t i,List.mem_map.mpr ⟨z i,w i,rfl⟩⟩
  · intro f
    apply v.byValue
    intro J p a e
    exact ((u.test (fun b => f (a,b))).reindex p).same (fun j => congrArg (fun c => f (c,z (p j))) (e j).symm)

theorem listed_const (hi : Bounded N (fun i => weight (s i))) (a : A) :
    Listed N s (fun _ => a) :=
  ⟨⟨[a],fun _ => .head _⟩,fun f => PT.const hi (encode (f a))⟩

theorem Ready.listed (h : Ready N s k) : Listed N s k := by
  refine ⟨⟨[false,true],fun i => by cases k i <;> simp⟩,?_⟩
  intro f
  exact (h.ite (h.const (f true)) (h.const (f false))).same (fun i => by cases k i <;> rfl)

theorem Listed.select (h : Ready N s k) {left right : I→A}
    (a : Listed N s left) (b : Listed N s right) :
    Listed N s (fun i => if k i then left i else right i) := by
  apply ((h.listed.pair (a.pair b)).map (fun u => if u.1 then u.2.1 else u.2.2))

theorem Listed.foldCases (v : Listed N s x) {l : List B} (f : I→B→Bool)
    (query : ∀ b, Ready N s (fun i => f i b)) :
    Listed N s (fun i => (l.filter (f i),x i)) := by
  induction l with
  | nil =>
    exact (listed_const (v.test (fun _ => true)).input []).pair v
  | cons b l ih =>
    exact (Listed.select (query b) (ih.map (fun u => (b::u.1,u.2))) ih).same
      (fun i => by simp only [List.filter_cons];cases f i b <;> rfl)

theorem listed_find (h : Bounded N (fun i => weight (s i))) (l : List A) (f : I→A→Bool)
    (query : ∀ a∈l, Ready N s (fun i => f i a)) :
    Listed N s (fun i => l.find? (f i)) := by
  induction l with
  | nil => exact listed_const h none
  | cons a l ih =>
    exact (Listed.select (query a (.head _)) (listed_const h (some a))
      (ih (fun b m => query b (.tail _ m)))).same (fun i => by simp only [List.find?_cons];cases f i a <;> rfl)

theorem Listed.branch (u : Listed N s x)
    (legal : ∀ {J : Type} (p : J→I) (a : A), (∀ i,x (p i)=a) →
      Listed (fun i => N (p i)) (fun i => s (p i)) (fun i => z (p i))) :
    Listed N s z := by
  classical
  obtain ⟨l,t⟩ := u.hit
  have bound (a : A) : ∃ e : List B, ∀ i, x i=a → z i∈e := by
    obtain ⟨m,g⟩ := (legal (fun j : {i // x i=a} => j.val) a (fun j => j.property)).hit
    exact ⟨m,fun i h => g ⟨i,h⟩⟩
  let sets := fun a => Classical.choose (bound a)
  refine ⟨⟨l.flatMap sets,fun i => List.mem_flatMap.mpr
    ⟨x i,t i,Classical.choose_spec (bound (x i)) i rfl⟩⟩,?_⟩
  intro f
  apply u.byValue
  intro J p a e
  exact (legal p a e).test f

end OnlineRTSP.Bit

