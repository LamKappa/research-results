import Word3.IndexRun

/-! Building and querying exact dictionaries with no precomputed table.
The length N can be zero. -/
set_option autoImplicit false
namespace Word3.Trie.Model
open Ram Batch
variable {X : Type} {C : Context X} {B d s N : X → ℕ}
  {K : X → ℕ → ℕ} {V : X → ℕ → ℤ} {mode : Bool} {w : ℕ}

theorem twice (n l k : ℕ) : charge n (2*l) k ≤ charge n l (k+1) := by
  have hm : 2*l+1 ≤ (l+1)*bits n := by
    have := Nat.mul_le_mul_left (l+1) (bits_two n)
    omega
  unfold charge
  rw [pow_succ',←mul_assoc]
  exact Nat.mul_le_mul_right _ hm

theorem build_table (h : Setup C B d s N) (a : Data C mode d N K V w) :
    Does C N (fun x _ => Indexed C B d s N (fun x => actual mode (N x) (K x) (V x)) x) := by
  obtain ⟨code,stop,r,j,run⟩ := prepare h a
  obtain ⟨t,ht⟩ := budget h
  obtain ⟨q,hq⟩ := width h w
  refine ⟨.seq code (build mode),stop,r+q,(j+1)+t+1+1+1,?_⟩
  intro x D m p
  obtain ⟨u,a',hp,tp,pre⟩ := run (p.weaken le_rfl (by omega))
  obtain ⟨y,b,hr,tr,ready⟩ := execute h a pre ((hq x).trans (p.width (by omega))) p.short
  exact ⟨y,_,.seq hp hr,charge.extra (charge.plus (tp.trans (twice ..))
    (tr.trans (ht x))) 1,ready⟩

theorem read_table {F : X → ℕ → ℤ} {f : X → ℕ} {g : X → ℤ} (hb : NatFast C B)
    (hd : Width C d) (hN : Bound C.n N) (hf : NatFast C f)
    (present : ∀ {x D m}, C.ready x D m →
      C.fence x ≤ B x ∧ span (B x) (N x) (d x) ≤ D.words ∧
        Present (B x) (d x) (1+N x*d x) (F x) m)
    (hi : ∀ x, f x < 2^d x) (eq : ∀ x, F x (f x) = g x)
    (hw : Bound C.n (fun x => (g x).natAbs)) : Fast C g :=
  query_fast (F:=F) hb hd ((Bound.const _ 1).add (hN.mul hd.read.word))
    present hf hi eq hw

end Word3.Trie.Model
