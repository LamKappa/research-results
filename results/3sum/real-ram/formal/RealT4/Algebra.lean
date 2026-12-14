import RealT4.JoinCompiler

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine

variable {I X A B Q : Type} [Fmt X] [Fmt A] [Fmt B] [Fmt Q]
  {C : Context I X} {n m : I → ℕ}

def Eval.unitUse {J S Y : Type} [Fmt S] [Fmt Y]
    {y : I → Y} (f : Eval C.unit y) (D : Context J S) (r : J → I)
    (lev : ∀ j, D.level j = C.level (r j)) (env : Eval D (fun j => C.data (r j))) :
    Eval D (fun j => y (r j)) :=
  f.reuse r env lev (fun _ => Nat.zero_le _)

def Role.times (a : Role C n A) (b : Role C m A) (h : Eval C.unit m) :
    Role C (fun i => n i*m i) A where
  atLevel := fun i j x => fuse (a.atLevel i (j/m i) x) (b.atLevel i (j%m i) x)
  emit := by
    intro J E inst D r he env t idx ht x row
    let d := Eval.unitUse (C:=C) h D r he env
    have hm : ∀ j, 0 < m (r j) := by
      intro j
      have hl := ht j
      by_contra hn
      rw [show m (r j) = 0 by omega,mul_zero] at hl;omega
    exact (a.emit D r he env (idx.div d)
      (fun j => (Nat.div_lt_iff_lt_mul (hm j)).mpr (ht j)) row).fuse
      (b.emit D r he env (idx.mod d) (fun j => Nat.mod_lt _ (hm j)) row)

def Role.append (a : Role C n A) (b : Role C m A) (h : Eval C.unit n) :
    Role C (fun i => n i+m i) A where
  atLevel := fun i j x => if j<n i then a.atLevel i j x else b.atLevel i (j-n i) x
  emit := by
    intro J E inst D r he env t idx ht x row
    let d := Eval.unitUse (C:=C) h D r he env
    apply (idx.lt d).test
    · let J₁ := {j : J // decide (t j < n (r j)) = true}
      let p : J₁ → J := fun j => j.val
      have hk (j : J₁) : t (p j)<n (r (p j)) := of_decide_eq_true j.property
      exact (a.emit (D.over p) (r ∘ p) (fun j => he (p j)) (env.over p)
        (idx.over p) hk (row.over p)).change (fun j => (ite_eq_left (hk j)).symm)
    · let J₂ := {j : J // decide (t j < n (r j)) = false}
      let p : J₂ → J := fun j => j.val
      have hk (j : J₂) : ¬t (p j)<n (r (p j)) := of_decide_eq_false j.property
      have hb (j : J₂) : t (p j) - n (r (p j)) < m (r (p j)) := by
        have := ht (p j)
        have := hk j
        omega
      exact (b.emit (D.over p) (r ∘ p) (fun j => he (p j)) (env.over p)
        ((idx.sub d).over p) hb (row.over p)).change (fun j => (ite_eq_right (hk j)).symm)

def Form.times (F G : Form C A B Q) : Form C A B Q where
  n := fun i => F.n i * G.n i
  depth := F.depth.mul G.depth
  small := F.small.times G.small
  a := F.a.times G.a G.depth
  b := F.b.times G.b G.depth
  q := F.q.times G.q G.depth

def Form.plus (F G : Form C A B Q) : Form C A B Q where
  n := fun i => F.n i+G.n i
  depth := F.depth.add G.depth
  small := F.small.add G.small
  a := F.a.append G.a F.depth
  b := F.b.append G.b F.depth
  q := F.q.append G.q F.depth

def eConst (z : ℤ) : Edge := (0,0,z)
def Role.const (C : Context I X) (A : Type) [Fmt A] (z : ℤ) : Role C (fun _ => 1) A where
  atLevel := fun _ _ _ => eConst z
  emit := by
    intro J E inst D _ _ _ _ _ _ _ _
    exact (D.const 0).both ((D.const 0).both (D.int z))

def Form.const (C : Context I X) (A B Q : Type) [Fmt A] [Fmt B] [Fmt Q] (z : ℤ) :
    Form C A B Q where
  n := fun _ => 1
  depth := C.unit.const 1
  small := Budget.const C.unit 1
  a := Role.const C A z
  b := Role.const C B 1
  q := Role.const C Q 1

def Form.minus (F G : Form C A B Q) := F.plus ((Form.const C A B Q (-1)).times G)
def Form.compl (F : Form C A B Q) := (Form.const C A B Q 1).minus F

theorem sum_grid (r s : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ j ∈ Finset.range (r*s), f (j/s) (j%s)) =
      ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range s, f i j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have he := Finset.mem_range.mp hj
    have hs : 0 < s := by omega
    rw [Nat.mul_comm r s,Nat.mul_add_div hs,Nat.div_eq_of_lt he,add_zero,
       Nat.mul_add_mod,Nat.mod_eq_of_lt he]

@[simp] theorem Form.times_val (F G : Form C A B Q) (i : I) (a : A) (b : B) (q : Q) :
    (F.times G).value i a b q = F.value i a b q * G.value i a b q := by
  simp only [value,times,Role.times,fuse_hit]
  rw [sum_grid _ _ (fun j k => hit (F.a.atLevel i j a) (F.b.atLevel i j b) (F.q.atLevel i j q) *
    hit (G.a.atLevel i k a) (G.b.atLevel i k b) (G.q.atLevel i k q))]
  rw [Finset.sum_mul];simp only [Finset.mul_sum]

@[simp] theorem Form.plus_val (F G : Form C A B Q) (i : I) (a : A) (b : B) (q : Q) :
    (F.plus G).value i a b q = F.value i a b q + G.value i a b q := by
  simp only [value,plus,Role.append]
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    simp [Finset.mem_range.mp hj]
  · apply Finset.sum_congr rfl
    intro j _
    simp

@[simp] theorem Form.const_val (z : ℤ) (i : I) (a : A) (b : B) (q : Q) :
    (Form.const C A B Q z).value i a b q = z := by
  simp [Form.value,Form.const,Role.const,hit,ask,eConst,contribution]

@[simp] theorem Form.minus_val (F G : Form C A B Q) (i : I) (a : A) (b : B) (q : Q) :
    (F.minus G).value i a b q = F.value i a b q - G.value i a b q := by
  simp [minus,sub_eq_add_neg]
@[simp] theorem Form.compl_val (F : Form C A B Q) (i : I) (a : A) (b : B) (q : Q) :
    F.compl.value i a b q = 1-F.value i a b q := by simp [compl]

end RealT4.Circuit
