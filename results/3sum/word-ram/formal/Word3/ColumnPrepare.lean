import Word3.ColumnRedirect

/-! Assemble the local tape using the representative row but read the
    target digits at the original input position, then invoke the exact
    integer decoder in a disjoint relocated window. -/
namespace Word3.Columns
open Word3.Ram Word3.Kron Word3.Zero Word3.Zero.Low Word3.Carry Word3.Accounting

def terminalTime (n b c K : ℕ) := Emit.timeFactor 0 c (2*b-1) K * ((n+2).log2+1)^(2*K)

variable {x : Instance} {p d h col out ptr K i s w n b κ g c : ℕ} [NeZero p]
    {m : Store} {q : Pattern d} {rep : Fin x.c → Fin x.c}

theorem readAt_bound (D K : ℕ) : readAt K+1 < endAt D K := by
  have hx : output (Emit.head 0 K) K + 5 ≤ Emit.start 0 K := le_max_right _ _
  have hy := base_lt D K
  unfold readAt startAt at *
  omega

theorem prepare_cell (hx : Admissible x n κ g) (hb : 2 ≤ b)
    (hs : Room s w (d+1) K (cellCount p h x.c) col out)
    (hw : Limits s w n κ b)
    (hr : RepRoom s (d+1) K x.c ptr out (cellCount p h x.c))
    (hrep : RepArray m ptr rep) (hp : m 10 = (ptr : ℤ))
    (hm : Params (d+1) b (p^h) (cellCount p h x.c) col out (carryWord q) (n^κ) n m)
    (j : Fin x.c) (E : Rank.Dig p h) (hc : m 21 = (cellID j E : ℤ)) (hfit : Fits w m)
    {U : Cell.Tables} (hshape : Shape (d+1) K U)
    (hcol : Stripe m col (cellCount p h x.c) (cellID (rep j) E) (entriesOf U)) :
    ∃ z, Run (x.tape n) (inputWords n) s w (.seq (collect K) target) m z
        (gatherTime (d+1) K+138+targetTime (d+1)+1) ∧
      Emit.Input 0 K (Cell.tgt b (n^κ) (x.C j) q) (rows U) (Relocate.view base z) ∧
      z 21 = (cellID j E : ℤ) ∧ z 0 = (base : ℤ) ∧ Prefix m z ∧
      (∀ i ≥ endAt (d+1) K, z i = m i) := by
  obtain ⟨y,h₁,hd,hptr,hraw,htarget,hy,hbase,hf,hh⟩ :=
    collect_run (I := x.tape n) (r := inputWords n) j E hs hr hrep hp hm hc hfit hshape hcol
  obtain ⟨z,h₂,hz,hg⟩ := target_run hx hw hs.target hb j E
    (hm.move hbase hf) hy htarget (h₁.safe hfit)
  have hlo := base_lt (d+1) K
  have hstart := target_position (d+1) K
  have hbefore : ∀ k < Emit.source 0 (d+1) K, Relocate.view base z k = Relocate.view base y k := by
    intro k hk
    exact hg _ (.inr ⟨Nat.le_add_right _ _, .inl (Nat.add_lt_add_left hk _)⟩)
  have hh' : 2 ≤ Emit.source 0 (d+1) K := by unfold startAt targetAt at hlo;omega
  refine ⟨z,.seq h₁ h₂,⟨(hbefore 0 (by omega)).trans hd,(hbefore 1 (by omega)).trans hptr,
      ?_,?_⟩,(hg.stable (.inl (by decide))).trans hy,
    (hg.stable (.inl (by decide))).trans hbase,hf.trans hg.fixed,?_⟩
  · apply Emit.has_before hraw
    intro i hi hj
    have hlen := hshape.2.1
    apply hbefore i
    unfold targetAt startAt at hstart
    omega
  · intro i
    change z (base+(Emit.source 0 (d+1) K+i.val)) = _
    rw [← Nat.add_assoc]
    exact hz _
  · intro i hi
    exact (hg.high (by omega) hi).trans (hh _ hi)

def Hits (x : Instance) (b off : ℕ) (q : Pattern d) (j : Fin x.c) (r : Finset Pair) : Prop :=
  ∃ i j', (x.A i,x.B j') ∈ r ∧ x.A i+x.B j' = x.C j ∧
    q = pattern d b (shifted off (x.A i)) (shifted off (x.B j'))

theorem invoke_cell (hx : Admissible x n κ g) (hb : 2 ≤ b) (hprime : 4*b < p)
    (hspan : 4*n^κ < b^(d+1)) (hd : d+1 ≤ c*((n+2).log2+1))
    (hs : Room s w (d+1) K (cellCount p h x.c) col out)
    (hw : Limits s w n κ b) (hwidth : (n+2)^Emit.degree 0 c (2*b-1) (2*b-1) (g+1) K ≤ w)
    (hr : RepRoom s (d+1) K x.c ptr out (cellCount p h x.c))
    (hrep : RepArray m ptr rep) (hp : m 10 = (ptr : ℤ))
    (hm : Params (d+1) b (p^h) (cellCount p h x.c) col out (carryWord q) (n^κ) n m)
    (j : Fin x.c) (E : Rank.Dig p h) (hc : m 21 = (cellID j E : ℤ)) (hfit : Fits w m)
    {r : Finset Pair} (hsub : r ⊆ pairsAll x)
    (hcap : (r.image fun t => residues p (Cell.err b (n^κ) (x.C j) q t)).card ≤ K)
    (hcol : Stripe m col (cellCount p h x.c) (cellID (rep j) E)
      (entriesOf (Cell.required x d b (n^κ) K r))) :
    ∃ y t, Run (x.tape n) (inputWords n) s w
        (.seq (.seq (collect K) target) (Relocate.program (Emit.process 0 K (2*b-1)))) m y t ∧
      t ≤ gatherTime (d+1) K+138+targetTime (d+1)+2+32*terminalTime n b c K ∧
      y (readAt K) = accepted b (n^κ) (x.C j) q r (countWeight x) ∧
      y (readAt K+1) = accepted b (n^κ) (x.C j) q r (valueWeight x) ∧
      (0 < y (readAt K) ↔ Hits x b (n^κ) q j r) ∧
      y 21 = (cellID j E : ℤ) ∧ y 0 = (base : ℤ) ∧ Prefix m y ∧
      ∀ i ≥ endAt (d+1) K, y i = m i := by
  obtain ⟨z,hprep,hinput,hz,h₀,hf,hh⟩ :=
    prepare_cell hx hb hs hw hr hrep hp hm j E hc hfit (required_shape _ _ _ _ _ _) hcol
  have hb' : 0 < b := by omega
  obtain ⟨z',t',hdec,ht,hcnt,hwt,hex,_⟩ := C5.retained_run
    (I := x.tape n) (R := inputWords n) hx hb' hprime hspan hd j q hsub hcap
    _ rfl hinput le_rfl hwidth
  let D : Device := ⟨x.tape n,inputWords n,s,w⟩
  have ha : Relocate.Area D base (Emit.footprint 0 (d+1) K) := ⟨by decide,hs.fits,hw.addr⟩
  obtain ⟨y,t,hcall,ht',hbase,hview,hkeep,_⟩ := Relocate.call ha h₀ (hprep.safe hfit) hdec
  have hread (i : ℕ) : y (base+i) = z' i := congrFun hview i
  have hcnt' : y (readAt K) = accepted b (n^κ) (x.C j) q r (countWeight x) :=
    (hread _).trans (hcnt.trans (C5.accepted_eq_positions hx hb' hspan q j hsub _ _).symm)
  have hwt' : y (readAt K+1) = accepted b (n^κ) (x.C j) q r (valueWeight x) := by
    rw [readAt,Nat.add_assoc, hread]
    exact hwt.trans (C5.accepted_eq_positions hx hb' hspan q j hsub _ _).symm
  have hh' := hkeep 21 (by decide) (.inl (by decide))
  refine ⟨y,_,.seq hprep hcall,?_,hcnt',hwt',?_,hh'.trans hz,hbase,?_,?_⟩
  · unfold terminalTime
    omega
  · rw [readAt,hread]
    exact hex
  · intro i hi
    exact (hkeep i (by omega) (.inl (by unfold base;omega))).trans (hf i hi)
  · intro i hi
    have hlow : 66 ≤ endAt (d+1) K := hs.low
    exact (hkeep i (by omega) (.inr hi)).trans (hh i hi)

end Word3.Columns
