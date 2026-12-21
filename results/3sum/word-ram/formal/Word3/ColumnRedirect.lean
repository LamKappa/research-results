import Word3.ColumnTarget

/-!
The corrected columns are required only on first representatives. Their
positions are canonical and zero-based. We also support any equal-valued
representative map when its rows are the ones physically supplied.
-/

namespace Word3.Columns
open Word3.Ram Word3.Kron Word3.Zero Word3.Zero.Low

variable {x : Instance} {p d h col out ptr K i s w r n b κ : ℕ} [NeZero p]
    {m I : Store} {q : Carry.Pattern d} {rep : Fin x.c → Fin x.c}

structure Reps (x : Instance) (rep : Fin x.c → Fin x.c) : Prop where
  same : ∀ j, x.C (rep j) = x.C j
  first : ∀ j l, x.C l = x.C j → (rep j).val ≤ l.val

theorem Reps.idem (h : Reps x rep) (j : Fin x.c) : rep (rep j) = rep j := by
  have h₁ := h.first (rep j) (rep j) rfl
  have h₂ := h.first j (rep (rep j)) ((h.same _).trans (h.same _))
  exact Fin.ext (Nat.le_antisymm h₁ h₂)

def RepArray {N : ℕ} (m : Store) (ptr : ℕ) (rep : Fin N → Fin N) : Prop :=
  ∀ j, m (ptr+j.val) = ((rep j).val : ℤ)

structure RepRoom (s D K N ptr out count : ℕ) : Prop where
  start : endAt D K ≤ ptr
  bound : ptr+N ≤ s
  apart : Stream.Far ptr out N (2*count)

theorem cellID_mod (j : Fin x.c) (E : Rank.Dig p h) :
    cellID j E % p^h = (Numbering.labels p h E).val := by
  rw [cellID,idAt,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (Numbering.labels p h E).isLt]

theorem redirect_run (j : Fin x.c) (E : Rank.Dig p h)
    (hs : Room s w (d+1) K (cellCount p h x.c) col out)
    (hr : RepRoom s (d+1) K x.c ptr out (cellCount p h x.c))
    (hrep : RepArray m ptr rep) (hp : m 10 = (ptr : ℤ))
    (hh : m 11 = (↑(p^h : ℕ))) (hc : m 21 = (cellID j E : ℤ)) :
    ∃ n, Run I r s w redirect m n 120 ∧
      n 4 = (cellID j E : ℤ) ∧ n 21 = (cellID (rep j) E : ℤ) ∧
      (∀ k, k ≠ 4 → k ≠ 21 → k ≠ 26 → k ≠ 27 → n k = m k) := by
  have hsz := hs.low_s
  have hstart := hr.start
  have hptr : 66 ≤ ptr := hs.low.trans hstart
  have hbound := hr.bound
  have hw := hs.short
  have hcnt := hs.answer
  have hj := cellID_lt j E
  have hj' := cellID_lt (rep j) E
  have hlabel : (rep j).val*p^h + (Numbering.labels p h E).val = cellID (rep j) E := rfl
  have hne : (↑(p^h : ℕ) : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.pow_pos (NeZero.pos _)).ne'
  let z₁ := Ram.set m 4 (cellID j E : ℤ)
  let z₂ := Ram.set z₁ 26 (j.val : ℤ)
  let z₃ := Ram.set z₂ 26 (↑(ptr+j.val : ℕ))
  let z₄ := Ram.set z₃ 27 ((rep j).val : ℤ)
  let z₅ := Ram.set z₄ 27 (↑((rep j).val*p^h : ℕ))
  let z₆ := Ram.set z₅ 26 ((Numbering.labels p h E).val : ℤ)
  let z₇ := Ram.set z₆ 21 (cellID (rep j) E : ℤ)
  have r₁ : Run I r s w (.atom (.copy 4 21)) m z₁ 16 :=
    run_copy (by omega) (by omega) hc (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.bin 26 .div 21 11)) z₁ z₂ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,show z₁ 21 = _ from (set_ne _ _ (by decide : 21 ≠ 4)).trans hc,
        show z₁ 11 = _ from (set_ne _ _ (by decide : 11 ≠ 4)).trans hh,ite_eq_right hne,
        ← Int.natCast_ediv,cellID_div])
      (by rw [Int.natAbs_natCast]; omega)
  have r₃ : Run I r s w (.atom (.bin 26 .add 10 26)) z₂ z₃ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [z₂,z₁,Ram.set,Op.eval,hp]) (by rw [Int.natAbs_natCast]; omega)
  have r₄ : Run I r s w (.atom (.load 27 26)) z₃ z₄ 16 :=
    run_load (by omega) (by omega) (by omega : ptr+j.val<s) (set_same _ _ _)
      (by simp [z₃,z₂,z₁,Ram.set,hrep j,show ptr+j.val ≠ 26 by omega,show ptr+j.val ≠ 4 by omega])
      (by rw [Int.natAbs_natCast];omega)
  have r₅ : Run I r s w (.atom (.bin 27 .mul 27 11)) z₄ z₅ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [z₄,z₃,z₂,z₁,Ram.set,Op.eval,hh]) (by rw [Int.natAbs_natCast];omega)
  have hf₅ (k : ℕ) (hne : k ≠ 4) (hl : k < 26) : z₅ k = m k :=
    (set_ne _ _ (by omega : k ≠ 27)).trans ((set_ne _ _ (by omega : k ≠ 27)).trans
      ((set_ne _ _ (by omega : k ≠ 26)).trans ((set_ne _ _ (by omega : k ≠ 26)).trans
        (set_ne _ _ hne))))
  have r₆ : Run I r s w (.atom (.bin 26 .mod 21 11)) z₅ z₆ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,hf₅ _ (by decide) (by decide),hf₅ _ (by decide) (by decide),
        hc,hh,ite_eq_right hne,←Int.natCast_emod,cellID_mod])
      (by rw [Int.natAbs_natCast];omega)
  have r₇ : Run I r s w (.atom (.bin 21 .add 27 26)) z₆ z₇ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [z₆,z₅,Ram.set,Op.eval,←hlabel]) (by rw [Int.natAbs_natCast];omega)
  refine ⟨z₇,.seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ (.seq r₅ (.seq r₆ (.seq r₇ .skip)))))),
    by simp [z₇,z₆,z₅,z₄,z₃,z₂,z₁,Ram.set], set_same _ _ _,?_⟩
  intro k k₁ k₂ k₃ k₄
  simp [z₇,z₆,z₅,z₄,z₃,z₂,z₁,Ram.set,k₁,k₂,k₃,k₄]

theorem collect_run (j : Fin x.c) (E : Rank.Dig p h)
    (hs : Room s w (d+1) K (cellCount p h x.c) col out)
    (hr : RepRoom s (d+1) K x.c ptr out (cellCount p h x.c))
    (hrep : RepArray m ptr rep) (hp : m 10 = (ptr : ℤ))
    (hm : Params (d+1) b (p^h) (cellCount p h x.c) col out (carryWord q) (n^κ) n m)
    (hc : m 21 = (cellID j E : ℤ)) (hfit : Fits w m)
    {U : Cell.Tables} (hshape : Shape (d+1) K U)
    (hx : Stripe m col (cellCount p h x.c) (cellID (rep j) E) (entriesOf U)) :
    ∃ z, Run I r s w (collect K) m z (gatherTime (d+1) K+138) ∧
      (Relocate.view base z) 0 = (↑(d+1 : ℕ)) ∧
      (Relocate.view base z) 1 = (Emit.source 0 (d+1) K : ℤ) ∧
      Packet.Has (Relocate.view base z) (Emit.start 0 K) (Emit.tape (rows U)) ∧
      z 23 = (targetAt (d+1) K : ℤ) ∧ z 21 = (cellID j E : ℤ) ∧
      z 0 = (base : ℤ) ∧ Prefix m z ∧ (∀ i ≥ endAt (d+1) K, z i = m i) := by
  have hlow := hs.low_s
  have hlo : 66 ≤ endAt (d+1) K := hs.low
  have hcol := hs.src
  obtain ⟨u,h₁,horig,hidx,hf⟩ :=
    redirect_run (I := I) (r := r) j E hs hr hrep hp hm.high hc
  have hf' : Prefix m u := by
    intro l hl
    exact hf l (by omega) (by omega) (by omega) (by omega)
  have hu := hm.move ((hf _ (by decide) (by decide) (by decide) (by decide)).trans hm.origin) hf'
  have hstripe := hx.move (n := u) (fun _ _ => hf _ (by omega) (by omega) (by omega) (by omega))
  obtain ⟨y,h₂,hD,ht,hraw,hptr,hg⟩ := gathered (I := I) (r := r) (by omega) hs
    (cellID_lt (rep j) E) hu hidx (h₁.safe hfit) hshape hstripe
  let z := Ram.set y 21 (cellID j E : ℤ)
  have hword : (cellID j E : ℤ).natAbs ≤ w := by rw [←hc]; exact hfit _
  have h₃ : Run I r s w (.atom (.copy 21 4)) y z 16 :=
    run_copy (by omega) (by omega) ((hg.stable (.inl (by decide : 4 < 22))).trans horig) hword
  have hrun := Run.seq h₁ (Run.seq h₂ h₃)
  rw [show gatherTime (d+1) K+138 = 120+(gatherTime (d+1) K+16+1)+1 by omega]
  have hview : Relocate.view base z = Relocate.view base y := by
    funext i
    exact set_ne _ _ (by unfold base;omega)
  refine ⟨z,hrun,by rwa [hview],by rwa [hview],by rwa [hview],
    (set_ne _ _ (by decide : 23 ≠ 21)).trans hptr,set_same _ _ _,?_,?_,?_⟩
  · exact (set_ne _ _ (by decide : 0 ≠ 21)).trans
      ((hg.stable (.inl (by decide))).trans hu.origin)
  · intro l hl
    exact (set_ne _ _ (by omega : l ≠ 21)).trans ((hg.fixed _ hl).trans (hf' _ hl))
  · intro i hi
    have hh := (base_lt (d+1) K).2.2
    exact (set_ne _ _ (by omega : i ≠ 21)).trans
      ((hg.high (by unfold base;omega) (by omega)).trans (hf _ (by omega) (by omega)
        (by omega) (by omega)))

end Word3.Columns
