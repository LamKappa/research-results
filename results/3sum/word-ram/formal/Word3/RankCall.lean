import Word3.RankDeploy
import Word3.RankMetadata
import Word3.Subroutine

/-! Launch the actual projection program at the first free word following
the immutable shift data. Inputs, representatives and output areas below
the dynamic base are protected by the caller's relocation proof. -/

namespace Word3.Rank.Deploy
open Word3.Ram DotRam Carry FieldRam
variable {p b κ d n k g h l t ell size s w : ℕ} [hp : Fact p.Prime]
variable {x : Instance} {m : Store} {q : Pattern d}

theorem raiseWord {I : Store} {r u v : ℕ} {a b : Store} {C : Code}
    (h : Run I r s u C a b t) (le : u ≤ v) : Run I r s v C a b t := by
  induction h with
  | skip => exact .skip
  | atom a hv => exact .atom a (hv.trans le)
  | seq _ _ ih jh => exact .seq ih jh
  | test s _ ih => exact .test s ih
  | stop s g => exact .stop s g
  | next s g _ _ ih jh => exact .next s g ih jh

def launch (p b κ k : ℕ) [Fact p.Prime] : Code :=
  Raw.next (.bin 0 .add (header k+13) (header k+14)) <|
    Raw.next (.store 0 (header k+3)) (Word3.Ram.Relocate.program (Raw.fullCode p b κ (2*k)))

def rawSize (p d k : ℕ) [Fact p.Prime] (x : Instance) :=
  Raw.fullSpace p (d+1) (2*k) (Raw.total x)

def launchTicks (p b κ k n : ℕ) [Fact p.Prime] :=
  32*Raw.statedTime p b κ (2*k) n+34

structure Matrix (p b M k offset : ℕ) [Fact p.Prime] (x : Instance)
    (q : Pattern d) (u : Store) : Prop where
  digits : BatchRam.MatrixData (Word3.Ram.Relocate.view offset u)
    (ApplyRam.source p (d+1) (2*k)) (Raw.allVectors p b M x q)
  projected : Raw.PositionRows p b M (2*k) x q (Word3.Ram.Relocate.view offset u)

theorem scratch_bounds (k n size : ℕ) (x : Instance) :
    60+k ≤ header k ∧ header k+63 < reps k ∧ reps k ≤ output k n ∧
    output k n ≤ matrix k n x ∧ matrix k n x ≤ scratch k n x size := by
  unfold scratch matrix output reps header
  omega

theorem launch_run (hx : Admissible x n κ g) (hb : 2 ≤ b) (hprime : 4*b < p)
    (hc : Raw.Count b (4*n^κ) d) (hin : Input m x n k h l t ell size q)
    (hs : scratch k n x size + rawSize p d k x ≤ s) (hw : s ≤ w)
    (hcap : (n+2)^Raw.wordFactor p b κ (2*k) ≤ w) (hm : Fits w m) :
    let B := scratch k n x size
    ∃ u time, Run (x.tape n) (inputWords n) s w (launch p b κ k) m u time ∧
      time ≤ launchTicks p b κ k n ∧
      u 0 = B ∧ Raw.metadata p (d+1) (2*k) (Raw.total x) (Word3.Ram.Relocate.view B u) ∧
      Matrix p b (n^κ) k B x q u ∧
      (∀ i, 9 ≤ i → i < B ∨ B+rawSize p d k x ≤ i → u i = m i) ∧ Fits w u := by
  let B := scratch k n x size
  let v := set m 0 B
  let y := set v B (Raw.bits q)
  have hbase : header k+63 < B := by
    obtain ⟨_,hr,ho,hma,hb⟩ := scratch_bounds k n size x
    exact hr.trans_le (ho.trans (hma.trans hb))
  have hhead : 60+k ≤ header k := (scratch_bounds k n size x).1
  have hraw : 17 ≤ rawSize p d k x :=
    (Nat.le_add_right 17 (Raw.address p (2*k)).span).trans ((Nat.le_succ _).trans (le_max_left _ _))
  change B + _ ≤ s at hs
  have h₁ : Run (x.tape n) (inputWords n) s w
      (.atom (.bin 0 .add (header k+13) (header k+14))) m v 16 :=
    atom_value (i := .bin 0 .add (header k+13) (header k+14)) (z := ↑B)
      (by simp [Instr.access];omega)
      (by rw [Instr.value,hin.matrixBase,hin.matrixWords,Op.eval];exact (Int.natCast_add _ _).symm)
      (by rw [Int.natAbs_natCast];omega)
  have h₂ : Run (x.tape n) (inputWords n) s w (.atom (.store 0 (header k+3))) v y 16 := by
    have hbits := (Raw.short_inputs p (2*k) hb hc q).2.1.trans hcap
    have hp₀ : v 0 = B := set_same _ _ _
    have aux := atom_value (I := x.tape n) (r := inputWords n) (s := s) (w := w) (m := v)
      (i := .store 0 (header k+3)) (z := ↑(Raw.bits q))
      (by simp [Instr.access,hp₀];omega)
      ((set_ne _ _ (by omega)).trans hin.bits) (by rw [Int.natAbs_natCast];omega)
    simpa only [Instr.dest,hp₀,Int.toNat_natCast] using aux
  have arg : Word3.Ram.Relocate.view B y 0 = ↑(Raw.bits q) := set_same _ _ _
  obtain ⟨z,c,rr,ct,_,_,_,_,_,pos,_,_⟩ :=
    Raw.project_with_count p (2*k) hx hb hprime hc q arg
  have data := Raw.resident_digits hx q hb hprime hc arg rr
  have hmeta := Raw.resident_layout hx q hb hprime hc arg rr
  let D : Device := ⟨x.tape n,inputWords n,s,w⟩
  have area : Word3.Ram.Relocate.Area D B (rawSize p d k x) := ⟨by omega,hs,hw⟩
  have hy : y 0 = B := (set_ne _ _ (by omega)).trans (set_same _ _ _)
  obtain ⟨out,clock,run,ht,h0,hview,frame,last⟩ :=
    Word3.Ram.Relocate.call area hy (h₂.safe (h₁.safe hm)) (raiseWord rr hcap)
  have full := Run.seq h₁ (.seq h₂ run)
  refine ⟨_,_,full,?_,h0,?_,?_,?_,last⟩
  · unfold launchTicks
    omega
  · rw [hview];exact hmeta
  · exact ⟨by rw [hview];exact data,by rw [hview];exact pos⟩
  intro i hi hoge
  exact (frame i hi hoge).trans ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)))

end Word3.Rank.Deploy
