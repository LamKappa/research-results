import BOne.ScoreSize

/-! The front scan can use the batched integer dot product in *both*
fields of its second test. It never inspects the supplier population
to compute that test. The first test still scans the retained views. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open scoped Classical
namespace BOne.Front
open Word3.Rank
variable {V W B Z M : Type} {p n : ℕ} [Fintype V] [Fintype W] [Fintype B]

def secondUsing (p : ℕ) (u : ℕ) (score : (Fin n → M) → ℕ → ℕ) (r : Fin n → M)
    (i : Fin n) : Test M :=
  ⟨p^2,1,score r i.val + p * (u * p^(n-i.val)),
     fun m => score (Function.update r i m) (i.val+1)⟩

variable (D : Front V W B Z p n) (f : M → Z → ZMod p) (order : List M) (seed : M)
  (score : (Fin n → M) → ℕ → ℕ)

def revised : ℕ → Fin n → M
  | 0 => fun _ => seed
  | j+1 =>
    let r := revised j
    if h : j < n then
      let i : Fin n := ⟨j,h⟩
      let y := D.first f r i
      let pick := Test.pick y (secondUsing p (Fintype.card B) score r i) y order
      Function.update r i (pick.getD seed)
    else r

theorem agree (he : ∀ r t, score r t = (D.supply f r t).card) (j : ℕ) :
    D.revised f order seed score j = D.scan f order seed j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [revised,scan,ih]
    simp only [secondUsing,he,second]

end BOne.Front
namespace BOne.Score.Fixed
open Word3.Rank Word3.Transform Screen
variable {T I G H E U C F M : Type} [AddCommGroup T] [AddCommGroup G] [DecidableEq I]
  [Fintype I] [Fintype T] [Fintype E] [Fintype H] [Fintype U] [Fintype G]
  [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup C]
  [DecidableEq E] [DecidableEq U] [Fintype F]
  {L : Layout T I G} {a c p n d : ℕ} [Fact p.Prime] {B : Block L H E U}
  {K : Kernel (E × U) F (·+·)}
  (R : Fixed B K) {A : Finset (Fin (a+c) → G)}
  (ha : ∀ x ∈ A, -x ∈ A) (D : Input H E U C (a+c))
  (e : SiteS H E (a+c) ≃+ Dig p d) (ell : (Fin (a+c) → U) ≃+ Dig p n)
  (f : M → Word3.Rank.Row p (d+1)) (order : List M) (seed : M)

def dots (a c : ℕ) (A : Finset (Fin (a+c) → G)) (D : Input H E U C (a+c))
    (e : SiteS H E (a+c) ≃+ Dig p d) (ell : (Fin (a+c) → U) ≃+ Dig p n)
    (f : M → Word3.Rank.Row p (d+1)) (r : Fin n → M) (t : ℕ) : ℕ :=
  (R.total a c A D (paint e ell f r 0) (Menu.initials ell t) / (R.factor (a+c):ℤ)).toNat

def assigned := (tests B ha D ell).revised (Menu.tests e f) order seed
    (R.dots a c A D e ell f) n

theorem assignments :
    R.assigned ha D e ell f order seed = rows B ha D e ell f order seed := by
  apply Front.agree
  intro r t
  rw [dots,R.count A D ha,Int.toNat_natCast]

end BOne.Score.Fixed
