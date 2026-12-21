import Word3.ColumnHeader
import Word3.Readback

/-! Write one original position's two answers in parallel contiguous
    blocks, while preserving all source columns and other output cells. -/
namespace Word3.Columns
open Word3.Ram Word3.Kron Word3.Zero Word3.Zero.Low Word3.Carry Word3.Accounting

variable {I m n z : Store} {s w r D K count col out i p h b g κ d c ptr N : ℕ}

def Frame (D K count out i : ℕ) (m n : Store) :=
  ∀ l ≥ endAt D K, l ≠ out+i → l ≠ out+count+i → n l = m l

def cellValue (out count i : ℕ) (m : Store) := (m (out+i), m (out+count+i))

theorem write_run (hs : Room s w D K count col out)
    (ho : m 13 = (out : ℤ)) (hcnt : m 15 = (count : ℤ)) (hc : m 21 = (i : ℤ))
    (hi : i < count) (hfit : Fits w m) :
    ∃ n, Run I r s w (write K) m n 69 ∧
      cellValue out count i n = (m (readAt K),m (readAt K+1)) ∧
      n 0 = m 0 ∧ Prefix m n ∧ n 21 = m 21 ∧ Frame D K count out i m n := by
  have h₀ := hs.dst
  have h₁ := hs.answer
  have h₂ : 66 ≤ endAt D K := hs.low
  have h₃ := hs.short
  have hrd := readAt_bound D K
  have hlow : 64 ≤ readAt K := Nat.le_add_right _ _
  let x := Ram.set m 26 (↑(out+i : ℕ))
  let y := Ram.set x (out+i) (m (readAt K))
  let z := Ram.set y 26 (↑(out+count+i : ℕ))
  let u := Ram.set z (out+count+i) (m (readAt K+1))
  have r₁ : Run I r s w (.atom (.bin 26 .add 13 21)) m x 16 :=
    run_bin _ (by omega) (by omega) (by omega) (by rw [Op.eval,ho,hc,Int.natCast_add])
      (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.store 26 (readAt K))) x y 16 :=
    run_store (by omega) (by omega) (by omega : out+i < s) (set_same _ _ _)
      (set_ne _ _ (by omega)) (hfit _)
  have hy : y 15 = (count : ℤ) := (set_ne _ _ (by omega : 15 ≠ out+i)).trans
    ((set_ne _ _ (by decide : 15 ≠ 26)).trans hcnt)
  have hy' : y 26 = (↑(out+i : ℕ)) :=
    (set_ne _ _ (by omega : 26 ≠ out+i)).trans (set_same _ _ _)
  have r₃ : Run I r s w (.atom (.bin 26 .add 26 15)) y z 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,hy',hy];omega) (by rw [Int.natAbs_natCast];omega)
  have r₄ : Run I r s w (.atom (.store 26 (readAt K+1))) z u 16 :=
    run_store (by omega) (by omega) (by omega : out+count+i < s) (set_same _ _ _)
      ((set_ne _ _ (by omega : readAt K+1 ≠ 26)).trans
        ((set_ne _ _ (by omega : readAt K+1 ≠ out+i)).trans (set_ne _ _ (by omega)))) (hfit _)
  have hf (l : ℕ) (h : l ≠ 26) (hx : l ≠ out+i) (hy : l ≠ out+count+i) : u l = m l :=
    (set_ne _ _ hy).trans ((set_ne _ _ h).trans ((set_ne _ _ hx).trans (set_ne _ _ h)))
  refine ⟨u,.seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ .skip))),?_,
    hf 0 (by omega) (by omega) (by omega),fun l h => hf l (by omega) (by omega) (by omega),
    hf 21 (by omega) (by omega) (by omega),fun l h => hf l (by omega)⟩
  exact Prod.ext ((set_ne _ _ (by omega : out+i ≠ out+count+i)).trans
    ((set_ne _ _ (by omega : out+i ≠ 26)).trans (set_same _ _ _))) (set_same _ _ _)

theorem leftNest {a b c d : Code} {t u : ℕ}
    (hr : Run I r s w (.seq (.seq a b) c) m n t) (hs : Run I r s w d n z u) :
    Run I r s w (.seq a (.seq b (.seq c d))) m z (t+u+1) := by
  cases hr with
  | @seq _ _ _ _ _ t' u' h₁ h₂ =>
    rw [show (t'+u'+1)+u+1 = t'+(u'+u+1)+1 by omega]
    exact reassoc h₁ (.seq h₂ hs)

variable {x : Instance} [NeZero p] {rep : Fin x.c → Fin x.c} {q : Pattern d}

theorem cell_run (hx : Admissible x N κ g) (hb : 2 ≤ b) (hprime : 4*b < p)
    (hspan : 4*N^κ < b^(d+1)) (hd : d+1 ≤ c*((N+2).log2+1))
    (hs : Room s w (d+1) K (cellCount p h x.c) col out)
    (hw : Limits s w N κ b) (hwidth : (N+2)^Emit.degree 0 c (2*b-1) (2*b-1) (g+1) K ≤ w)
    (hr : RepRoom s (d+1) K x.c ptr out (cellCount p h x.c))
    (hrep : RepArray m ptr rep) (hp : m 10 = (ptr : ℤ))
    (hm : Params (d+1) b (p^h) (cellCount p h x.c) col out (carryWord q) (N^κ) N m)
    (j : Fin x.c) (E : Rank.Dig p h) (hc : m 21 = (↑(cellID j E+1 : ℕ))) (hfit : Fits w m)
    {r : Finset Pair} (hsub : r ⊆ pairsAll x)
    (hcap : (r.image fun t => residues p (Cell.err b (N^κ) (x.C j) q t)).card ≤ K)
    (hcol : Stripe m col (cellCount p h x.c) (cellID (rep j) E)
      (entriesOf (Cell.required x d b (N^κ) K r))) :
    ∃ y t, Run (x.tape N) (inputWords N) s w (cell b K) m y t ∧
      t ≤ cellTime (d+1) K (terminalTime N b c K) ∧
      cellValue out (cellCount p h x.c) (cellID j E) y = Readback.tally x b (N^κ) (x.C j) q r ∧
      (0 < y (out+cellID j E) ↔ Hits x b (N^κ) q j r) ∧
      y 21 = (cellID j E : ℤ) ∧ y 0 = (base : ℤ) ∧ Prefix m y ∧
      Frame (d+1) K (cellCount p h x.c) out (cellID j E) m y := by
  have hi := cellID_lt j E
  have hlow : 66 ≤ endAt (d+1) K := hs.low
  have h₀ := hs.low_s
  have h₁ := hs.src
  have h₂ := hr.start
  have h₃ := hs.answer
  have h₄ := hs.short
  let u := Ram.set m 21 (cellID j E : ℤ)
  have hdec : Run (x.tape N) (inputWords N) s w (.atom (.bin 21 .sub 21 17)) m u 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,hc,hm.one];omega) (by rw [Int.natAbs_natCast];omega)
  have hf : Prefix m u := by
    intro l hl
    exact set_ne _ _ (by omega)
  have hu := hm.move ((set_ne _ _ (by decide : 0 ≠ 21)).trans hm.origin) hf
  have hrep' : RepArray u ptr rep :=
    fun t => (set_ne _ _ (by omega : ptr+t.val ≠ 21)).trans (hrep t)
  have hstripe := hcol.move (n := u) (fun l _ => set_ne _ _ (by omega))
  obtain ⟨z,t,hstep,ht,hc',hw',hh,hz,hbase,hg,hhigh⟩ := invoke_cell
    hx hb hprime hspan hd hs hw hwidth hr hrep' ((hf 10 (by decide)).trans hp)
    hu j E (set_same _ _ _) (hdec.safe hfit) hsub hcap hstripe
  have hfit' := hstep.safe (hdec.safe hfit)
  obtain ⟨y,hwrite,hout,hy,hk,hy',hframe⟩ :=
    write_run (I := x.tape N) (r := inputWords N) hs ((hg 13 (by decide)).trans hu.result)
      ((hg 15 (by decide)).trans hu.cells) hz hi hfit'
  have hrun := Run.seq hdec (leftNest hstep hwrite)
  rw [hc',hw'] at hout
  refine ⟨y,_,hrun,by unfold cellTime;omega,hout,?_,hy'.trans hz,hy.trans hbase,
    hf.trans (hg.trans hk),?_⟩
  · have hcnt : y (out+cellID j E) = accepted b (N^κ) (x.C j) q r (countWeight x) :=
      congrArg Prod.fst hout
    rw [hcnt,←hc']
    exact hh
  · intro l hl hne hne'
    exact (hframe l hl hne hne').trans ((hhigh _ hl).trans (set_ne _ _ (by omega : l ≠ 21)))

end Word3.Columns
