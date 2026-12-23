import StaticCore.DependentChoices
import StaticCore.BitPool
namespace OnlineRTSP.Bit
open Stack Stored

variable {A B : Type}

def depthList (expandNode : A → List A) (root : A) : Nat → List A
  | 0 => [root]
  | k+1 => (depthList expandNode root k).flatMap expandNode

structure RecRule (c : A → List A) (f : Nat → A → B) (step : (A → B) → A → B) : Prop where
  eq : ∀ k x g, (∀ u ∈ c x, g u=f k u) → step g x=f (k+1) x

def budgetRule [Codec A] [Codec B] (c : A → List A) (root : A) (f : Nat → A → B)
    (k b d : Nat) :=
  (∀ j, j ≤ k → width (depthList c root j) ≤ b) ∧ (∀ j a, j ≤ k → width (f j a) ≤ d)

theorem slot_eq [DecidableEq A] {c : A → List A} {f : Nat → A → B}
    {step : (A → B) → A → B} (rule : RecRule c f step) (root : A) (base : B)
    {k u : Nat} (h : u < k) :
    let larger := depthList c root (k-(u+1))
    let previous := save (depthList c root (k-u)) (f u)
    save larger (step (lookup base previous))=save larger (f (u+1)) := by
  intro larger previous
  unfold Stored.save
  apply List.map_congr_left
  intro x m
  apply congrArg (Prod.mk x)
  apply rule.eq
  intro a e
  apply saved
  rw [show k-u=k-(u+1)+1 by omega,depthList]
  exact List.mem_flatMap.mpr ⟨x,m,e⟩

variable {I : Type} {n : I → Nat} {s : I → Expr} {X Y : I → Type}
    [ca : ∀ i, Codec (X i)] [cb : ∀ i, Codec (Y i)]
    {c : ∀ i, X i → List (X i)} {root : ∀ i, X i}
    {k b d : I → Nat}

theorem depth_cost (r : Calc n s root) (children : Apply n s c)
    (clock : Unary n s k) (small : Bounded n b)
    (bound : ∀ i j, j ≤ k i → width (depthList (c i) (root i) j) ≤ b i) :
    Calc n s (fun i => depthList (c i) (root i) (k i)) := by
  apply clock.walk (fun i => depthList (c i) (root i)) r.singleton small bound
  intro J z v j _ ctx _ old
  exact old.flatMap (fun i => c (v i))
    (fun a t => (children.pull v ctx) Visit.i (fun q => q.a) t a)

theorem table_cost [∀ i, DecidableEq (X i)] [∀ i, Faithful (X i)]
    {f : ∀ i, Nat → X i → Y i} {step : ∀ i, (X i → Y i) → X i → Y i} {v : ∀ i, Y i}
    (r : Calc n s root) (clock : Unary n s k)
    (children : Apply n s c) (fallback : Calc n s v) (start : Apply n s (fun i => f i 0))
    (run : ∀ {J : Type} {z : J → Expr} (p : J → I) (g : ∀ j, X (p j) → Y (p j)),
      Ready (fun j => n (p j)) z (fun j => s (p j)) →
      Apply (fun j => n (p j)) z g → Apply (fun j => n (p j)) z (fun j => step (p j) (g j)))
    (rule : ∀ i, RecRule (c i) (f i) (step i))
    (small : Bounded n b) (vals : Bounded n d)
    (bound : ∀ i, budgetRule (c i) (root i) (f i) (k i) (b i) (d i)) :
    Calc n s (fun i => f i (k i) (root i)) := by
  let table := fun i j => save (depthList (c i) (root i) (k i-j)) (f i j)
  have t : Calc n s (fun i => table i (k i)) := by
    apply clock.walk table _ (foot small vals)
    · intro i j hj
      exact saved_width ((bound i).1 _ (Nat.sub_le ..)) (fun a _ => (bound i).2 j a hj)
    · intro J z p j active ctx now old
      have t0 := (clock.reindex p).after ctx
      have count := t0.asList.drop (now.add (now.const 1))
      have arity := count.unary
      simp only [List.length_drop,List.length_replicate] at arity
      have front := depth_cost (r.pull p ctx) (children.pull p ctx) arity
        (small.reindex p) (fun u t ht => (bound (p u)).1 t (Nat.le_trans ht (Nat.sub_le ..)))
      have g := old.table (fallback.pull p ctx)
      have work := front.save (run p _ ctx g)
      exact work.same (fun u => slot_eq (rule (p u)) (root (p u)) (v (p u)) (active u))
    · exact (depth_cost r children clock small (fun i => (bound i).1)).save start
  exact (t.lookup fallback r).same (fun i => by simp [table,depthList,Stored.save,lookup])

end OnlineRTSP.Bit
