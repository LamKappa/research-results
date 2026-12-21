import Word3.RankHeader

/-!
A single fixed machine execution searches the field, builds every candidate
coefficient vector, and applies all rows to a matrix supplied after its
working array. The program is independent of both dimensions d and n.
-/

namespace Word3.Rank
open Word3.Ram

namespace Scalar

theorem dest_scratch {A : Type} {C : Context A} {N : A → ℕ} (n : Calc C N) (F : A → ℕ → ℕ)
    (a : ℕ) (ha : C.lo ≤ a)
    (f : Calc (iterCtx C N (fun _ _ => 0) a ha) (fun y => F y.1 y.2.val)) :
    a+6 ≤ (writeArray n F a ha f).dest := by
  unfold writeArray
  dsimp only
  omega

end Scalar

namespace ApplyRam
open FieldRam BatchRam DotRam
variable {p d K n s w : ℕ} [hp : Fact p.Prime] {m : Store}

def program (p K : ℕ) [Fact p.Prime] : Code :=
  .seq (FieldRam.program p K)
    (.seq (ProductsRam.initRegs (start p K+3) (dest p K)) (ProductsRam.program p))

def source (p d K : ℕ) [Fact p.Prime] := space p d K + 1
def output (p d K n : ℕ) [Fact p.Prime] := source p d K + n*d
def words (p d K n : ℕ) [Fact p.Prime] := output p d K n + height p d K*n
def steps (p d K n : ℕ) [Fact p.Prime] :=
  cap p d K + height p d K * (n*(139*d+143)+75) + 157

theorem pointer_layout (p K : ℕ) [Fact p.Prime] :
    17 ≤ start p K+3 ∧ start p K + 3 < dest p K := by
  have h : start p K+6 ≤ dest p K := by
    unfold dest writer
    exact Scalar.dest_scratch _ _ _ _ _
  have hl : 17 ≤ start p K := Nat.le_add_right _ _
  omega

theorem height_le (K : ℕ) (hd : 0 < d) : height p d K ≤ space p d K :=
  (Nat.le_mul_of_pos_right _ hd).trans (Nat.le_add_left _ _)

theorem run (I : Store) (r : ℕ) (xs : Fin n → Dig p d) (hd : 0 < d)
    (hs : words p d K n ≤ s) (hw : s ≤ w) (hcap : cap p d K ≤ w) (hpw : p*p ≤ w)
    (hm : m 0 = d) (hn : m (space p d K) = n) (hx : MatrixData m (source p d K) xs) :
    ∃ out ticks, Run I r s w (program p K) m out ticks ∧ ticks ≤ steps p d K n ∧
      (∀ j : Fin (height p d K), ∀ i : Fin n,
        out (output p d K n + j.val*n + i.val) =
          ↑((menu p d K (atRow p d K j.val)) (xs i)).val) ∧
      (∀ i, space p d K ≤ i → (i < output p d K n ∨ words p d K n ≤ i) → out i = m i) ∧
      MatrixData out (dest p K)
        (fun j : Fin (height p d K) => wordVector p d K (atRow p d K j.val)) := by
  have hwork : space p d K ≤ s := by unfold words output source at hs;omega
  have hpos : 0 < height p d K := Nat.pow_pos (Nat.pow_pos hp.out.pos)
  have hdw : d ≤ w := (Nat.le_mul_of_pos_left d hpos).trans
    ((Nat.le_add_left _ (dest p K)).trans (hwork.trans hw))
  obtain ⟨u,t,rc,ht,h0,_,hptr,hy,hpres⟩ :=
    FieldRam.run p K d I r hwork hw hcap hm
  obtain ⟨hlo,hptr'⟩ := pointer_layout p K
  have hn' : u (space p d K) = n := (hpres _ le_rfl).trans hn
  obtain ⟨v,ri,hargs,hinit⟩ :=
    ProductsRam.initRegs_run (t := height p d K) (n := n) (d := d) I r hw
      hlo hptr' hd hs h0 hptr hn' hdw
  have hdest : 17 ≤ dest p K := hlo.trans hptr'.le
  have hspace : 17 ≤ space p d K := hdest.trans (Nat.le_add_right _ _)
  have hsrc : 17 ≤ source p d K := hspace.trans (Nat.le_succ _)
  have hX : MatrixData v (source p d K) xs := by
    intro i j
    have hl : space p d K ≤ source p d K + i.val*d+j.val := by unfold source;omega
    exact (hinit _ (hspace.trans hl)).trans ((hpres _ hl).trans (hx i j))
  have hY : MatrixData v (dest p K)
      (fun j : Fin (height p d K) => wordVector p d K (atRow p d K j.val)) :=
    fun j i => (hinit _ (by omega)).trans (hy j i)
  have hbase : dest p K + height p d K*d ≤ output p d K n := by
    change space p d K ≤ space p d K + 1 + n*d
    omega
  obtain ⟨out,rr,hframe,_,hres⟩ := ProductsRam.all_rows (c := output p d K n) I r hw hpw
    xs _ hsrc hdest le_rfl hbase hs ((height_le K hd).trans (hwork.trans hw)) hargs hX hY
  refine ⟨_,_,.seq rc (.seq ri rr),?_,?_,?_,hframe.records hdest hbase hY⟩
  · unfold steps
    omega
  · intro j i
    rw [← Rows.evaluated_eq]
    change out _ = ↑(Rows.dot (xs i) (wordVector p d K (atRow p d K j.val))).1.val
    rw [Rows.dot_value]
    exact hres j i
  · intro i hi hd'
    exact (hframe i (hspace.trans hi) hd').trans
      ((hinit _ (hspace.trans hi)).trans (hpres i hi))

end ApplyRam
end Word3.Rank
