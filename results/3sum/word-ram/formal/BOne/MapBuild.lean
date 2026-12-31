import BOne.MapFire

/-! Return the directory to physical addresses. Child pointers
are node numbers and survive relocation unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 8500
namespace BOne.Dict
open Word3 Word3.Ram Word3.Trie BOne.Arrays
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {B N d S T : X → ℕ} {k : (x : X) → Fin (N x) → ℕ}
    {v : (x : X) → Fin (N x) → ℤ}

def base (B N : X → ℕ) (x : X) := B x+head (N x)
def high (N d : X → ℕ) (x : X) := 1+N x*d x
def indexed (B d : X → ℕ) {N : X → ℕ} (k : (x : X) → Fin (N x) → ℕ)
    (v : (x : X) → Fin (N x) → ℤ) (x : X) (y : Store) :=
  Present (base B N x) (d x) (high N d x) (total (k x) (v x)) y

theorem edges (a b i k : ℕ) : edge (a+b) i k = a+edge b i k := by
  simp [edge,add_assoc]

theorem translate {y : Store} {a b n h : ℕ} {f : ℕ → ℤ}
    (p : Present b n h f (Relocate.view a y)) : Present (a+b) n h f y := by
  obtain ⟨t,u,z,v⟩ := p
  refine ⟨t,u,⟨?_,?_⟩,?_⟩
  · intro i hi
    rw [edges]
    exact z.null i hi
  · intro q hq i hi
    rw [edges]
    exact z.jump q hq i hi
  · intro j hj
    rw [Trie.value,content,field,edges]
    exact v j hj

theorem endpoint (n d b : ℕ) : past (b+head n) (1+n*d) = b+size n d := edges .. 

def Done (C : Context X) (B d : X → ℕ) {N : X → ℕ} (k : (x : X) → Fin (N x) → ℕ)
    (v : (x : X) → Fin (N x) → ℤ) : Ram.Goal X :=
  fun x D m y => C.ready x D y ∧ Fill.Frame C B (room N d) x m y ∧ indexed B d k v x y

theorem Input.build (a : Input C d k v) (hb : NatFast C B) (g : Fill.Free C B (room N d)) :
    Does C N (Done C B d k v) := by
  have g₁ : Fill.Free C B (fun x => head (N x)) :=
    sub g (fun _ => le_rfl) (fun _ => Nat.add_le_add_left (size_ge ..) _)
  have load := Fill.start g₁ hb (head_fast a.count) a.header
  have run := a.invoke hb g
  have j : Does C (fun x => head (N x)+N x) (Done C B d k v) := by
    refine load.seq run (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · intro x D m y _ l
      obtain ⟨c,u⟩ := g₁.place l.1
      exact ⟨l.1,c,u,l.2.2⟩
    · intro x D m y z h l r
      have frame : Fill.Frame C B (room N d) x m z := by
        intro i lo hi
        have j : i < B x ∨ B x+head (N x) ≤ i :=
          hi.imp_right (fun k => (Nat.add_le_add_left (size_ge ..) _).trans k)
        exact (r.2 i lo hi).trans (l.2.1 i lo j)
      exact ⟨Arrays.ready g h frame,frame,translate r.1⟩
  refine rescale j ⟨18,fun x => ?_⟩
  apply le_trans _ (Nat.mul_le_mul_left (N x+1) (fixed (bits_two (C.n x)) 18))
  unfold head
  omega

end BOne.Dict
