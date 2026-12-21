import Word3.RankScatter

namespace Word3.Rank.Deploy.Scatter
open Word3.Ram DotRam
variable {s w dst src n step width offset : ℕ} {m u : Store}

def readable (dst src n width step s : ℕ) :=
  ∀ i < n, src+i*step < s ∧ (src+i*step < dst ∨ dst+n*width ≤ src+i*step)

def immutable (m u : Store) := ∀ i, i < 2 ∨ (14 ≤ i ∧ i < 18) ∨ i=20 ∨ i=21 → u i = m i

theorem loop_run (I : Store) (r : ℕ) (hs : s ≤ w) (hw : offset < width)
    (hl : 22 ≤ src) (hd : 22 ≤ dst) (he : dst+n*width ≤ s) (hstep : step ≤ 1)
    (hr : readable dst src n width step s)
    (mem : Row m dst src n step width offset) (safe : Word3.Ram.Fits w m) :
    ∃ out, Run I r s w loop m out (n*105+3) ∧ out 2 = ↑(dst+n*width) ∧
      (∀ j < n, out (address dst width offset j) = m (src+j*step)) ∧
      frame m out dst n width offset ∧ immutable m out := by
  induction n generalizing m dst src with
  | zero =>
    exact ⟨m,.stop (by omega) (by simpa using mem.count),
      by simpa using mem.dstAddr,fun _ hi => by omega,fun _ _ _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    have hn := Nat.le_mul_of_pos_right (n+1) (show 0 < width by omega)
    have hsrc := hr 0 (Nat.succ_pos _)
    rw [Nat.zero_mul,Nat.add_zero] at hsrc
    rw [Nat.succ_mul] at he hn hsrc
    obtain ⟨u,ru,next,write,keep⟩ := body_run I r hs hw hd (by omega) hsrc.1
      hstep (by omega) mem safe
    have remaining (j) (hj : j < n) :
        src+step+j*step < s ∧ (src+step+j*step < dst ∨ dst+n*width+width ≤ src+step+j*step) := by
      have h := hr (j+1) (by omega)
      rw [Nat.succ_mul,Nat.succ_mul] at h
      omega
    have ok : readable (dst+width) (src+step) n width step s := by
      intro j hj
      have := remaining j hj
      omega
    obtain ⟨out,ro,dest,values,guard,saved⟩ := ih (by omega) (by omega) (by omega) ok next (ru.safe safe)
    have ha : dst+n.succ*width = dst+width+n*width := by rw [Nat.succ_mul];omega
    rw [show n.succ*105+3 = 101+(n*105+3)+4 by omega,ha]
    refine ⟨_,.next (by omega) (by rw [mem.count];omega) ru ro,dest,?_,?_,
      fun _ hi => (saved _ hi).trans (keep _ (by omega) (by omega))⟩
    · intro j hj
      cases j with
      | zero =>
        have hv := guard.outside hw
        simp only [address,zero_mul,add_zero]
        exact (hv.middle (by omega) (by omega)).trans write
      | succ j =>
        have hv := values j (by omega)
        have h := remaining j (by omega)
        rw [keep _ (by omega) (by omega)] at hv
        unfold address at hv ⊢
        rw [Nat.succ_mul,Nat.succ_mul,show dst+(j*width+width)=dst+width+j*width by omega,
          show src+(j*step+step)=src+step+j*step by omega]
        exact hv
    intro i hi hu
    have guard' : out i = u i := by
      apply guard _ hi
      intro j hj
      have := hu (j+1) (by omega)
      unfold address at this ⊢
      rw [Nat.succ_mul] at this
      omega
    have h := hu 0 (Nat.succ_pos _)
    simp only [address,zero_mul,add_zero] at h
    exact guard'.trans (keep _ (by omega) h)

end Word3.Rank.Deploy.Scatter
