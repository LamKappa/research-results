import BOne.OuterLimit

/-! The single-list reduction is a machine transformation assuming
the stronger three-list contract. The compact version starts with
only two length words and the three padded arrays X, f and g.
Both versions charge the larger original I/O allowance. -/
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 2100000
set_option maxHeartbeats 730000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288
namespace BOne.Single
open Word3 Word3.Ram BOne.Arrays
variable {κ w : ℕ}
namespace Outer
variable (A : Child κ w) (short : Bool)

def Spec (short : Bool) (κ w : ℕ) :=
  ∃ (c : Code) (d C : ℕ), 0 < d ∧ 0 < C ∧
    ∀ n (a : Single), Admissible a.input n κ w →
      ∃ y s t, c.size ≤ limit n d ∧ s ≤ limit n d ∧ sourceSize short n ≤ limit n d ∧
        Ram.Fits (limit n d) (sourceLine short n a) ∧
        Run (sourceLine short n a) (sourceSize short n) s (limit n d) c Word3.zero y t ∧
        4*a.len ≤ s ∧ a.answers y ∧
        Word3.total n s t ^ 10000 ≤ C * (n+2)^18158 ∧
        s^100000 ≤ C * (n+2)^162883

theorem line_le (n : ℕ) : sourceSize short n ≤ inputWords n := by
  cases short <;> simp [sourceSize,inputWords];omega

include A in
theorem checked : Spec short κ w := by
  obtain ⟨c,K,u,e,run⟩ := compiled A short
  obtain ⟨d,hd,g⟩ := choose A short K u (machine K c)
  refine ⟨machine K c,d,receipt A K e,hd,Nat.succ_pos _,?_⟩
  intro n a h
  let x : V κ w := ⟨n,a,h,K⟩
  have r := g x rfl
  obtain ⟨start,ready⟩ := init A short (x:=x) rfl r
  obtain ⟨y,j,p,b,ok⟩ := run ready
  have t : 16+j+1 ≤ charge (x.n+x.K) (A.time x.n) e+17 := by
    change j ≤ charge (x.n+x.K) (A.time x.n) e at b
    omega
  obtain ⟨clock,memory⟩ := prices A x e t
  exact ⟨y,space A x,16+j+1,r.program,r.cells,(line_le short n).trans r.line,r.tape,
    start.seq p,(size_both A x).2,ok,clock,memory⟩

end Outer
end BOne.Single

namespace BOne

def NativeSingle : Prop :=
  ∀ κ w, 0 < κ → Single.Outer.Spec true κ w

theorem StrongThree.single (h : StrongThree) : SingleList := by
  intro κ w _
  obtain ⟨a⟩ := Single.children h κ w
  exact Single.Outer.checked a false

theorem StrongThree.native (h : StrongThree) : NativeSingle := by
  intro κ w _
  obtain ⟨a⟩ := Single.children h κ w
  exact Single.Outer.checked a true

theorem RankInput.complete (h : RankInput) : ThreeList ∧ SingleList ∧ NativeSingle :=
  ⟨h.three,h.checked.single,h.checked.native⟩

end BOne
