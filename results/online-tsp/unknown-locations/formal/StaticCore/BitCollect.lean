import StaticCore.BitParity
import StaticCore.StoredTSP
namespace OnlineRTSP.Bit
open Stack

variable {X A : Type}

def listing (pick : X → Option (A × X)) : Nat → X → X × List A
  | 0,x => (x,[])
  | k+1,x =>
    match pick x with
    | none => (x,[])
    | some (a,y) =>
      let z := listing pick k y
      (z.1,a::z.2)

def collectOne (old : X × List A) (item : Option (A × X)) : X × List A :=
  match item with
  | none => old
  | some (a,x) => (x,old.2++[a])

theorem listing_next (pick : X → Option (A × X)) (k : Nat) (x : X) :
    listing pick (k+1) x=collectOne (listing pick k x) (pick (listing pick k x).1) := by
  induction k generalizing x with
  | zero =>
    simp only [listing]
    cases pick x <;> rfl
  | succ k ih =>
    rw [listing,listing]
    cases e : pick x with
    | none => simp [collectOne,e]
    | some q =>
      rcases q with ⟨a,y⟩
      simp only [ih y]
      cases pick (listing pick k y).1 <;> rfl

structure SafeList [Codec A] (pick : X → Option (A × X)) (safe : X → Prop) (b : Nat) : Prop where
  next : ∀ {x a y}, safe x → pick x=some (a,y) → safe y ∧ width a ≤ b

theorem listing_width [Codec A] {pick : X → Option (A × X)} {safe : X → Prop} {b : Nat}
    (cost : SafeList pick safe b) (k : Nat) {x : X} (valid : safe x) :
    safe (listing pick k x).1 ∧ width (listing pick k x).2 ≤ 1+k*(b+1) := by
  induction k generalizing x with
  | zero => rw [listing,Nat.zero_mul,Nat.add_zero];exact ⟨valid,Nat.le_refl _⟩
  | succ k ih =>
    rw [listing,Nat.succ_mul]
    cases e : pick x with
    | none => exact ⟨valid,by change 1 ≤ _;omega⟩
    | some q =>
      rcases q with ⟨a,y⟩
      have h := cost.next valid e
      obtain ⟨v,p⟩ := ih h.1
      refine ⟨v,?_⟩
      simp only [width_cons];have := h.2;omega

variable {I : Type} {n : I → Nat} {s : I → Expr} {S T R : I → Type}
    [ct : ∀ i, Codec (T i)] [cr : ∀ i, Codec (R i)]
    {pick : ∀ i, S i → Option (T i × S i)} {init : ∀ i, S i} {k b d : I → Nat}

theorem Unary.collect (clock : Unary n s k) (f : ∀ i, S i → R i) (safe : ∀ i, S i → Prop)
    (initial : Calc n s (fun i => f i (init i))) (good : ∀ i, safe i (init i))
    (cap : Bounded n b) (base : Bounded n d)
    (size : ∀ i x, safe i x → width (f i x) ≤ d i)
    (valid : ∀ i, SafeList (pick i) (safe i) (b i))
    (go : ∀ {J : Type} {z : J → Expr} (p : J → I) (x : ∀ j, S (p j)),
      (∀ j, safe (p j) (x j)) →
      Ready (fun j => n (p j)) z (fun j => s (p j)) →
      Calc (fun j => n (p j)) z (fun j => f (p j) (x j)) →
      Calc (fun j => n (p j)) z (fun j => ((pick (p j)) (x j)).map (fun a => (a.1,f (p j) a.2)))) :
    Calc n s (fun i => (listing (pick i) (k i) (init i)).2) := by
  let repr := fun i (u : S i × List (T i)) => (f i u.1,u.2)
  let F := fun i j => repr i (listing (pick i) j (init i))
  have bound := (base.plus ((Bounded.const _ 1).plus (clock.bound.times
    (cap.plus (Bounded.const _ 1))))).plus (Bounded.const _ 1)
  have result : Calc n s (fun i => F i (k i)) := by
    have empty : Calc n s (fun i => ([] : List (T i))) := PT.const initial.input .tip
    apply clock.walk F (initial.pair empty) bound
    · intro i m le
      obtain ⟨v,u⟩ := listing_width (valid i) m (good i)
      simp only [F,repr,width_pair]
      exact Nat.add_le_add (Nat.add_le_add (size _ _ v)
        (Nat.le_trans u (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ le)))) (Nat.le_refl _)
    · intro J z p m _ ctx _ old
      let w := fun j => listing (pick (p j)) (m j) (init (p j))
      have g := go p (fun j => (w j).1)
        (fun j => (listing_width (valid _) _ (good _)).1) ctx old.fst
      have res : Calc (fun j => n (p j)) z
          (fun j => repr (p j) (collectOne (w j) (pick (p j) (w j).1))) := by
        apply g.casesOf (fun j x => repr (p j) (collectOne (w j) x)) old
        intro K z' q a _ e out
        exact out.snd.pair ((old.snd.pull q e).append out.fst.singleton)
      exact res.same (fun j => by simp only [F,w,listing_next])
  exact result.snd

end OnlineRTSP.Bit
