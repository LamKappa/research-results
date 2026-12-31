import BOne.AlignSize

/-! Actual time and space charged on the rounded repetition
schedule. The two estimates use the identical dense program. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Size.Plan
open Word3 Word3.Ram BOne.Seven BOne.Arrays
variable {κ p m J b : ℕ} [hp : Fact p.Prime] {T : Parameters κ p m J b} (A : Plan T)

def queries (n : ℕ) := Emitter.card p m (A.depth n)

def denseWords (n : ℕ) :=
  A.queries n + Layer.denseSpace (Fr p m) A.baseRank A.back A.depth A.queries n

def denseTicks (n : ℕ) :=
  Layer.denseTime (Fr p m) J A.baseRank A.lead A.back A.depth A.queries n + A.queries n

theorem paid_bounds (n : ℕ) (big : 100 ≤ A.depthLevel n) :
    A.denseWords n ≤ A.depthLevel n ^ (memBits+2) ∧
    A.denseTicks n ≤ A.depthLevel n ^ (timeBits+3) := by
  obtain ⟨v,u,_,q,_⟩ := A.main_capacity n
  have cap : Prefix.volume (Fr p m) A.baseRank A.back A.depth n =
      Seven.rest p m J A.dense.power (A.tileNo n) * FCount p m (A.depth n) := by
    rw [Prefix.volume,fr_size]
    rfl
  refine Layer.measured (s:=A.depth) (c:=A.back) (u:=A.lead)
    (F:=Fr p m) (r:=A.baseRank) (t:=A.queries) (J:=J)
    n big (A.shapes n) (Emitter.size (p:=p) (m:=m) (s:=A.depth n)) ?_ ?_ ?_
  · rw [cap];exact v.trans_eq (budget_eq p m (A.depth n) (memBits+1))
  · rw [cap];exact u.trans_eq (budget_eq p m (A.depth n) (timeBits+1))
  · rw [queries,out_size]
    exact q.trans_eq (budget_eq p m (A.depth n) timeBits)

theorem get_copies {X : Type} {B : Context X} {v d : X → ℕ} {k : ℕ}
    (w : Width B d) (pos : 0 < k) (e : ∀ x, d x = k * v x) : Width B v := by
  constructor
  · exact (w.read.div (.const B k)).change fun x => by rw [e x,Nat.mul_div_cancel_left _ pos]
  · exact w.short.of_le fun x => (Nat.le_mul_of_pos_left _ pos).trans_eq (e x).symm

private theorem algebra (j u c : ℕ) :
    j*((prefixBits*(scoreBits*c)+suffixBits*(scoreBits*c))*u) =
      j*(rankBits*scoreBits*u)*c := by
  rw [←Nat.add_mul,show prefixBits+suffixBits=rankBits by decide]
  ring

theorem copies_eq (n : ℕ) : A.depth n = A.stride * A.copies n := by
  unfold depth Certificate.Tables.depth lead back prefixGroups suffixGroups tileNo stride
  exact algebra J A.dense.power (A.copies n)

private theorem scaled_width {X : Type} {B : Context X} {n : X → ℕ} {f g : ℕ → ℕ} {k : ℕ}
    (d : Width B (f ∘ n)) (p : 0 < k) (e : ∀ n, f n = k*g n) :
    Width B (g ∘ n) :=
  get_copies (d:=f ∘ n) (v:=g ∘ n) d p (fun x => e (n x))

theorem width_copies {X : Type} {B : Context X} {n : X → ℕ}
    (d : Width B (A.depth ∘ n)) : Width B (A.copies ∘ n) :=
  scaled_width (f:=A.depth) (g:=A.copies) (n:=n) (k:=A.stride) d A.stride_pos A.copies_eq

theorem product_width {X : Type} {B : Context X} {n : X → ℕ} {f : ℕ → ℕ}
    (d : Width B (f ∘ n)) (i j : ℕ) :
    Width B ((fun x => i*(j*f x)) ∘ n) :=
  (d.left j).left i

theorem lengths {X : Type} {B : Context X} {n : X → ℕ}
    (d : Width B (A.depth ∘ n)) :
    Width B (A.lead ∘ n) ∧ Width B (A.back ∘ n) := by
  have w := A.width_copies (n:=n) d
  unfold lead back prefixGroups suffixGroups tileNo
  exact ⟨product_width (f:=A.copies) (n:=n) w prefixBits scoreBits,
    product_width (f:=A.copies) (n:=n) w suffixBits scoreBits⟩

end BOne.Size.Plan
