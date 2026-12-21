import Word3.RankRawResult

/-! Recover the control registers of the frozen Raw.fullCode proof.
Reconstruct each phase with the same bounds and use Run.unique to identify
the actual final memory. These registers locate the two persistent arrays. -/

namespace Word3.Rank.Raw
open Word3.Ram Word3.Carry DotRam BatchRam FieldRam Scalar ApplyRam
variable {p b κ d n h K s w : ℕ} [hp : Fact p.Prime] {x : Instance} {m : Store}

def metadata (p d K N : ℕ) [Fact p.Prime] (m : Store) : Prop :=
  ProductsRam.Args m (source p d K) (space p d K) (words p d K N) d N 0

private theorem preserves_layout (hx : Admissible x n κ h) (pat : Pattern d)
    (hb : 2 ≤ b) (hprime : 4*b < p) (hpw : p*p ≤ w) (hmass : 4*n^κ ≤ w)
    (hbits : bits pat ≤ w) (hr : inputWords n ≤ w) (hw : s ≤ w)
    (hs : words p (d+1) K (total x) ≤ s) (hcap : cap p (d+1) K ≤ w)
    (md : m 0 = ↑(d+1)) (mq : m (space p (d+1) K) = ↑(bits pat)) {y : Store} {clock : ℕ}
    (program_run : Run (x.tape n) (inputWords n) s w (program p b κ K) m y clock) :
    metadata p (d+1) K (total x) y := by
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
  obtain ⟨out,rr,_,args,_⟩ :=
    ProductsRam.all_rows (c := startY) I r hw hpw xs ys hsrc hdest le_rfl hbase hY
      ((height_le K (Nat.succ_pos d)).trans (hZ.le.trans hw)) regs hX hV
  have all := Run.seq rf (Run.seq rv (Run.seq rz rr))
  rw [(program_run.unique all).1]
  exact args

theorem full_layout (hx : Admissible x n κ h) (pat : Pattern d)
    (hb : 2 ≤ b) (hprime : 4*b < p) (hpw : p*p ≤ w) (hmass : 4*n^κ ≤ w)
    (hbits : bits pat ≤ w) (hr : inputWords n ≤ w) (hw : s ≤ w)
    (hs : fullSpace p (d+1) K (total x) ≤ s) (hcap : cap p (d+1) K ≤ w)
    (haddr : (scale p K (d+1))^(address p K).exp ≤ w)
    (hcount : Count b (4*n^κ) d) (hm : m 0 = ↑(bits pat)) {y : Store} {clock : ℕ}
    (program_run : Run (x.tape n) (inputWords n) s w (fullCode p b κ K) m y clock) :
    metadata p (d+1) K (total x) y := by
  let S := space p (d+1) K
  let tmp := slot p K
  have htmp : 17 ≤ tmp := Nat.le_add_right _ _
  have hts : tmp < s := (le_max_left _ _).trans hs
  have hws : words p (d+1) K (total x) ≤ s := (le_max_right _ _).trans hs
  have hzs : S < s := by
    unfold words output source at hws
    unfold S
    omega
  have hpos : 0 < height p (d+1) K := Nat.pow_pos (Nat.pow_pos hp.out.pos)
  have hdD : d+1 ≤ S := (Nat.le_mul_of_pos_left _ hpos).trans (Nat.le_add_left _ _)
  have ht₀ : (m 0).natAbs ≤ w := by rw [hm,Int.natAbs_natCast];exact hbits
  have hbw : b ≤ w := by have := prime_width hpw;omega
  obtain ⟨u,ru,hu,hc,fu⟩ := saveWidth_run (m := m) x hw htmp hts hb hbw (by omega) hmass
    hr hcount ht₀
  have htmp' : 1 + (address p K).span ≤ tmp := by unfold tmp slot;omega
  obtain ⟨v,t,rv,ht,hpres,hval⟩ :=
    (address p K).run (d+1) u (x.tape n) (inputWords n) tmp w hu htmp' haddr
  change t ≤ (scale p K (d+1))^(address p K).exp at ht
  change v 1 = ↑S at hval
  have hv : v tmp = ↑(bits pat) := (rv.outside le_rfl).trans (hc.trans hm)
  let z := set v S (bits pat)
  have rstore : Run (x.tape n) (inputWords n) s w (.atom (.store 1 tmp)) v z 16 := by
    have r' := atom_value (m := v) (I := x.tape n) (r := inputWords n) (s := s) (w := w)
      (i := .store 1 tmp) (z := ↑(bits pat)) (by simp [Instr.access,hval];omega)
      hv (by rw [Int.natAbs_natCast];exact hbits)
    simpa only [Instr.dest,hval,Int.toNat_natCast] using r'
  have hz : z 0 = ↑(d+1) := (set_ne _ _ (by omega)).trans ((hpres 0 (by decide)).trans hu)
  obtain ⟨out,t',run',ht',he,hmat,hframe⟩ :=
    Raw.run hx pat hb hprime hpw hmass hbits hr hw hws hcap hz (set_same _ _ _)
  have all := Run.seq ru (Run.seq (more_memory rv hts.le) (Run.seq rstore run'))
  rw [(program_run.unique all).1]
  exact preserves_layout hx pat hb hprime hpw hmass hbits hr hw hws hcap hz (set_same _ _ _) run'

theorem resident_layout (hx : Admissible x n κ h) (pat : Pattern d)
    (hb : 2 ≤ b) (hprime : 4*b < p) (hc : Count b (4*n^κ) d) (hm : m 0 = ↑(bits pat))
    {out : Store} {t : ℕ}
    (hr : Run (x.tape n) (inputWords n) s w (fullCode p b κ K) m out t) :
    metadata p (d+1) K (total x) out := by
  obtain ⟨_,hs,hcap,haddr,hp2,_⟩ := resources p b κ K d (total_le hx)
  have hw := (polylog_bound p K hb hc).trans (short_time _ _ _ _ _)
  obtain ⟨hM,hbits,hr'⟩ := short_inputs p K hb hc pat
  obtain ⟨z,_,hz,_⟩ := full_run hx pat hb hprime (hp2.trans hw) hM hbits hr'
    (hs.trans hw) le_rfl (hcap.trans hw) (haddr.trans hw) hc hm
  rw [(hr.unique hz).1]
  exact full_layout hx pat hb hprime (hp2.trans hw) hM hbits hr' (hs.trans hw) le_rfl
    (hcap.trans hw) (haddr.trans hw) hc hm hz

end Word3.Rank.Raw
