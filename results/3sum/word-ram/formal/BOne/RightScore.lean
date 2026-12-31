import BOne.RoleOutput
import BOne.ScoredRows

/-! Right-column specification, written on ordered (a,b) records.
It is obtained by running the left-column tests on (B,A). This does not
assert an identity of scores on (A,B). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
namespace BOne.Roles
open Word3 Word3.Rank
variable {p m s d h l t k b J κ g : ℕ} [Fact p.Prime]
variable (D : Data ℤ p d) (P : Plan p d h l) (k : ℕ)

def highRight : Checks (Index p d (2*k)) :=
  let r := fun i => P.highStep (menu p d (2*k) i)
  ⟨⟨p,1,D.collision P,fun i => D.collision (r i)⟩,
   ⟨p^k,p,D.bucket P k,fun i => D.bucket (r i) k⟩,
   ⟨p^(2*k),p,third D P k,fun i => third D (r i) k⟩⟩

def lowRight : Checks (Index p d (2*k)) :=
  let r := fun i => P.lowStep (menu p d (2*k) i)
  ⟨⟨p,1,D.collision P,fun i => D.collision (r i)⟩,
   ⟨p^k,p,D.bucket P k,fun i => D.bucket (r i) k⟩,
   ⟨p^k,1,third D P k,fun i => third D (r i) k⟩⟩

def lastRight : Checks (Index p d (2*k)) :=
  let r := fun i => P.lowStep (menu p d (2*k) i)
  ⟨⟨p,1,D.collision P,fun i => D.collision (r i)⟩,
   ⟨p,1,0,fun _ => 0⟩,
   ⟨p^k,1,third D P k,fun i => third D (r i) k⟩⟩

theorem checks {E : Type} (S : Returns E p d t) (hs : S.items = ∅) :
    highRight D P k = (exchange D).highChecks P k ∧
    lowRight D P k = (exchange D).middleChecks P k ∧
    lastRight D P k = (exchange D).tailChecks P S k ∧
    highRight (exchange D) P k = D.highChecks P k ∧
    lowRight (exchange D) P k = D.middleChecks P k ∧
    lastRight (exchange D) P k = D.tailChecks P S k := by
  have a {h l : ℕ} (U : Plan p d h l) := (paired D U k).1
  have b {h l : ℕ} (U : Plan p d h l) := (paired D U k).2.1
  simp only [highRight,lowRight,lastRight,Data.highChecks,Data.middleChecks,Data.tailChecks,
    Returns.total,Returns.trial,retained,hs,Finset.filter_empty,Finset.sum_empty,
    a,b,right_eq,twice,and_self]

/-- For the fixed table variant, the output order is restored after the
role change. Neither input list is required to be a set. -/
theorem right_output {T : Size.Parameters κ p m J b} (A : Size.Plan T) {n : ℕ}
    (hn : A.start ≤ n) {x : Instance} (hx : Admissible x n κ g) :
    x.Rows (reorder (A.full n (turn x))) :=
  output x (A.checked hn (admissible hx)).2

theorem both_original {T : Size.Parameters κ p m J b} (A : Size.Plan T) {n : ℕ}
    (hn : A.start ≤ n) {x : Instance} (hx : Admissible x n κ g) :
    let u := A.full n x
    let v := reorder (A.full n (turn x))
    x.Rows u ∧ x.Rows v ∧ ∀ c : Fin x.c,
      u (4*c.val) = v (4*c.val) ∧ u (4*c.val+1) = v (4*c.val+1) := by
  have a := (A.checked hn hx).2
  have b := right_output A hn hx
  exact ⟨a,b,fun c => ⟨(a c).1.trans (b c).1.symm,(a c).2.1.trans (b c).2.1.symm⟩⟩

end BOne.Roles
