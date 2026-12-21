import Word3.RankRawPrepare

/-! Field search, all candidate coefficients, signed input conversion
and all menu projections on a single original input tape. -/

namespace Word3.Rank.Raw
open Word3.Ram Word3.Carry DotRam BatchRam FieldRam ApplyRam
variable {p b κ d n h K s w : ℕ} [hp : Fact p.Prime] {x : Instance} {m : Store}

def program (p b κ K : ℕ) [Fact p.Prime] : Code :=
  .seq (FieldRam.program p K) <|
    .seq (prepare p b κ (start p K+3)) <|
      .seq (ProductsRam.initRegs (start p K+3) (dest p K)) (ProductsRam.program p)

def ticks (p κ d K L : ℕ) [Fact p.Prime] :=
  steps p d K L + readTicks κ d L + 1

def Evaluated (p K d : ℕ) [Fact p.Prime] (x : Instance) (xs : Fin (total x) → Dig p d)
    (out : Store) : Prop :=
  ∀ j : Fin (height p d K), ∀ i : Fin (total x),
    out (output p d K (total x) + j.val*total x + i.val) =
      ↑((menu p d K (atRow p d K j.val)) (xs i)).val

theorem run (hx : Admissible x n κ h) (pat : Pattern d)
    (hb : 2 ≤ b) (hprime : 4*b < p) (hpw : p*p ≤ w) (hmass : 4*n^κ ≤ w)
    (hbits : bits pat ≤ w) (hr : inputWords n ≤ w) (hw : s ≤ w)
    (hs : words p (d+1) K (total x) ≤ s) (hcap : cap p (d+1) K ≤ w)
    (md : m 0 = ↑(d+1)) (mq : m (space p (d+1) K) = ↑(bits pat)) :
    ∃ out t, Run (x.tape n) (inputWords n) s w (program p b κ K) m out t ∧
      t ≤ ticks p κ (d+1) K (total x) ∧
      Evaluated p K (d+1) x (allVectors p b (n^κ) x pat) out ∧
      MatrixData out (dest p K)
        (fun j : Fin (height p (d+1) K) => wordVector p (d+1) K (atRow p (d+1) K j.val)) ∧
      ∀ i, words p (d+1) K (total x) ≤ i → out i = m i := by
  let I := x.tape n
  let r := inputWords n
  let L := total x
  let Y := height p (d+1) K
  let Z := space p (d+1) K
  let W := words p (d+1) K L
  let startX := source p (d+1) K
  let startY := output p (d+1) K L
  let xs := allVectors p b (n^κ) x pat
  let ys := fun j : Fin Y => wordVector p (d+1) K (atRow p (d+1) K j.val)
  have hW : W ≤ s := hs
  have hY : startY + Y*L ≤ s := hW
  have hReady : Z+1+L*(d+1) ≤ s := le_trans (Nat.le_add_right startY _) hY
  have hZ : Z < s := by omega
  have hdt : d+1 ≤ w := by
    have ht : 0 < Y := Nat.pow_pos (Nat.pow_pos hp.out.pos)
    have hl : dest p K + Y*(d+1) = Z := rfl
    have := Nat.le_mul_of_pos_left (d+1) ht
    omega
  obtain ⟨u,t,rf,ht,hu,_,hptr,hdata,fu⟩ :=
    FieldRam.run p K (d+1) I r hZ.le hw hcap md
  obtain ⟨hlo,hhi⟩ := pointer_layout p K
  have hdZ : dest p K ≤ Z := Nat.le_add_right _ _
  have hPtrZ := hhi.trans_le hdZ
  obtain ⟨v,rv,h0,hcnt,hv,fv⟩ := prepare_run hx pat hb hprime (prime_width hpw) hmass
    hbits hr hw hlo hPtrZ hReady hu hptr ((fu _ le_rfl).trans mq)
  have hptr' : v (start p K+3) = ↑Z :=
    (fv _ hlo (Or.inl hPtrZ)).trans hptr
  obtain ⟨z,rz,regs,fz⟩ := ProductsRam.initRegs_run (t := Y) (n := L) (d := d+1) I r hw
    hlo hhi (Nat.succ_pos _) hs h0 hptr' hcnt hdt
  have hdest : 17 ≤ dest p K := hlo.trans hhi.le
  have hZ' : 17 ≤ Z := hdest.trans hdZ
  have hsrc : 17 ≤ startX := hZ'.trans (Nat.le_succ _)
  have hbase : dest p K + Y*(d+1) ≤ startY := by
    change Z ≤ Z+1+L*(d+1)
    omega
  have hX : MatrixData z startX xs :=
    fun i j => (fz _ (show 17 ≤ startX + i.val*(d+1)+j.val by omega)).trans (hv i j)
  have hV : MatrixData z (dest p K) ys := by
    intro j i
    let addr := dest p K+j.val*(d+1)+i.val
    have hlo' : 17 ≤ addr := by unfold addr;omega
    have hlt : addr < Z := by
      have he := Nat.mul_le_mul_right (d+1) j.isLt
      rw [Nat.succ_mul] at he
      change dest p K+j.val*(d+1)+i.val < dest p K+Y*(d+1)
      omega
    exact (fz addr hlo').trans ((fv addr hlo' (Or.inl hlt)).trans (hdata j i))
  obtain ⟨out,rr,hframe,_,hres⟩ :=
    ProductsRam.all_rows (c := startY) I r hw hpw xs ys hsrc hdest le_rfl hbase hY
      ((height_le K (Nat.succ_pos d)).trans (hZ.le.trans hw)) regs hX hV
  refine ⟨_,_,.seq rf (.seq rv (.seq rz rr)),?_,?_,hframe.records hdest hbase hV,?_⟩
  · change t+(readTicks κ (d+1) (total x)+(152+(Y*(L*(139*(d+1)+143)+75)+3)+1)+1)+1 ≤
      cap p (d+1) K+Y*(L*(139*(d+1)+143)+75)+157+readTicks κ (d+1) (total x)+1
    omega
  · intro j i
    rw [← Rows.evaluated_eq]
    change out _ = ↑(Rows.dot (xs i) (ys j)).1.val
    rw [Rows.dot_value]
    exact hres j i
  · intro i hi
    have he : startY+Y*L ≤ i := hi
    have hY' : Z+1+L*(d+1) = startY := rfl
    have hl : 17 ≤ i := by omega
    exact (hframe i hl (Or.inr he)).trans ((fz i hl).trans
      ((fv i hl (Or.inr (show Z+1+L*(d+1) ≤ i by omega))).trans
      (fu i (show Z ≤ i by omega))))

end Word3.Rank.Raw
